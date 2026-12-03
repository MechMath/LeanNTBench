/- @problem
id:          NT-0319
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex20
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex20.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/329
upstream:
reviewed_by:
defects:     twice repaired (2026-10-22 concrete piAb; 2026-10-23 Hyp19All);
             see metadata/NT-0319-source-audit.md.
-/
import Mathlib
import Common.ClassField.Modulation
import Common.ClassField.PiAbModulation

/-! NT0319 V2: complete standalone proof of the current Hyp19All authority.
Reused proof components are copied inline with their attribution.
The all-Galois kernel clause forces inertia to vanish in finite abelian
quotients. Normalized stabilizer degree then identifies pi-ab with Zhat;
valuation residues give the actual norm quotients. Their continuous, natural
comparison identifies the supplied universal norm completion with pi-ab. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false


/- Inlined from Common/ClassField/DegreeModulation.lean, preserving original attribution. -/


/-! The normalized degree map in Neukirch IV.6 Exercise 15, printed p. 309.
The predicate specifies the component of a modulation morphism by the actual
degree homomorphism on point stabilizers. It does not assert existence. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B Sec6B.IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The absolute residue degree of a pointed connected finite G-set:
the index of d(G_x) in the profinite integers. -/
noncomputable def absoluteDegree (d : G → ZHatModel) {X : BSet G}
    (x : X.carrier) : ℕ := (dImg G d x).index

/-- The components are d_x = d / [Ẑ : d(G_x)]. Multiplying out avoids a
chosen division operation on the profinite integers. For continuous
surjective d the index is positive, so this pins the component uniquely.
The concrete πᵃᵇ- and Ẑ-modulation conditions are supplied separately. -/
def IsNormalizedDegreeMap (d : G → ZHatModel)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (δ : GModulationHom G P Z) : Prop :=
  ∀ (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)),
    absoluteDegree G d x •
      ιZ X hX (δ.app X ((ιP X hX x).symm
        (Additive.ofMul (QuotientGroup.mk σ)))) = d (σ : G)

end DegreeModulation
end LeanNTBench.ClassField

/- Inlined from Common/ClassField/ModulationReciprocity.lean, preserving original attribution. -/


/-! The finite-level Frobenius/prime-element formula specifying reciprocity
for a modulation, as in Neukirch IV.(5.2) and IV.6 Exercise 18. -/
namespace LeanNTBench.ClassField
namespace ModulationReciprocity
open Sec6B Sec6B.IV_6_common Sec6B.IV_6_ex20 DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- An actual finite coset space is connected. This supplies the index
needed to evaluate the valuation on its object. -/
theorem quotient_connected (S : OpenSubgroup G) : IsConn G (quotObj G S S.isOpen) := by
  refine ⟨⟨QuotientGroup.mk 1⟩, ?_⟩
  intro a b
  induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
      refine ⟨b * a⁻¹, ?_⟩
      change QuotientGroup.mk (b * a⁻¹ * a) = QuotientGroup.mk b
      rw [inv_mul_cancel_right]

/-- Formula (5.2) on a proposed homomorphism. The subgroup fixing Sigma
is generated, topologically, by the positive Frobenius lift and the
inertia subgroup fixing the maximal unramified extension of X. The norm
is the actual push along G/S → Y. The prime element is specified by
its valuation being 1. No existence or independence is assumed here. -/
def IsReciprocity (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y)
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range)) : Prop :=
  ∀ (x : X.carrier) (ε : ↥(deck G f)) (σ : G),
    σ ∈ MulAction.stabilizer G (f.1 x) → ε.val x = σ • x →
    (∃ n : ℕ, 0 < n ∧ d σ = ((n * absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) →
    ∀ (S : OpenSubgroup G) (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)),
      S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure →
      ∀ π : A.obj (quotObj G S S.isOpen),
        ιZ (quotObj G S S.isOpen) (quotient_connected G S)
          (v.app (quotObj G S S.isOpen) π) = 1 →
        r ε = Multiplicative.ofAdd (QuotientAddGroup.mk
          (A.push (quotientPointMor G S S.isOpen (f.1 x) hS) π))

end ModulationReciprocity
end LeanNTBench.ClassField

/- Reused from NT0319LRepairSpec.lean (Laplace worker).
The definition Hyp19All now comes from the current Common authority. -/


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# NT-0319 (Laplace worker): repair specification for the Ex20 hypothesis set

The R5 counterexample (`NT0319R5CurrentAuthorityBlocker.lean`,
`exact_repaired_statement_false`, gate-verified against the current repaired
Bench statement, std-3 axioms) shows that `Hyp18 + Hyp19` (cyclic Galois
tests only) admit a model — a genuine valued graph modulation augmented by
`ZMod 2`-valued functions on inertia-fixed points over `A5 × Ẑ` — whose norm
completion carries a nonzero 2-torsion class at the point object, while
`piAbModulation G` there is `Ẑ` (torsion-free).  Hence no bijective `Ψ`
exists: the repaired statement is still false.

The obstruction sector is invisible to `Hyp19` because that hypothesis tests
only Galois maps with CYCLIC deck group, while the regular `A5`-cover has
nonabelian deck group `A5`.  This file states the strengthening that excludes
the obstruction — at ALL Galois maps, the norm index equals `#(deck)^ab` (the
book's own formula, which the Common `Hyp19` narrowed to the fiber
cardinality, equal only for cyclic deck groups) and the push kernel is the
full norm-relations subgroup — and proves it implies the book's cyclic
`Hyp19`.

At the `A5`-regular cover of the point in the R5 model, the deck group is `A5`
(perfect), so the strengthened index clause requires the push range to be
EVERYTHING (`#(deck)^ab = 1`), but the extra `ZMod 2` summand's push range is
`0` (the regular cover has no inertia-fixed points) — excluding the
counterexample (`NT0319LModelDeath.augmented_not_hyp19All`, gate-verified).
-/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex19

open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

section Compatibility

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)

/-- Pulling back along a deck power iterates the pullback. -/
theorem pull_deckMor_pow_apply (σ : ↥(deck G f)) (k : ℕ) (a : A.obj X) :
    A.pull (deckMor G f (σ ^ k)) a = (A.pull (deckMor G f σ))^[k] a := by
  induction k with
  | zero =>
    show A.pull (deckMor G f 1) a = a
    have h : deckMor G f (1 : ↥(deck G f)) = 𝟙 X := by
      apply Subtype.ext
      funext x
      show (((1 : ↥(deck G f)) : Equiv.Perm X.carrier)) x = x
      rw [show ((1 : ↥(deck G f)) : Equiv.Perm X.carrier) = 1 from rfl]
      rfl
    rw [h, A.pull_id]
    rfl
  | succ k ih =>
    have h : deckMor G f (σ ^ (k + 1)) = deckMor G f σ ≫ deckMor G f (σ ^ k) := by
      apply Subtype.ext
      funext x
      show ((σ ^ (k + 1) : ↥(deck G f)) : Equiv.Perm X.carrier) x =
        (deckMor G f (σ ^ k)).1 ((deckMor G f σ).1 x)
      rw [pow_succ]
      show (((σ ^ k * σ : ↥(deck G f)) : Equiv.Perm X.carrier)) x = _
      rw [show ((σ ^ k * σ : ↥(deck G f)) : Equiv.Perm X.carrier) =
          ((σ ^ k : ↥(deck G f)) : Equiv.Perm X.carrier) *
            ((σ : ↥(deck G f)) : Equiv.Perm X.carrier) from rfl]
      rw [Equiv.Perm.mul_apply]
      rfl
    rw [h, A.pull_comp]
    show A.pull (deckMor G f σ) (A.pull (deckMor G f (σ ^ k)) a) = _
    rw [ih]
    exact (Function.iterate_succ_apply' _ _ _).symm

/-- The telescoping range inclusion: for `ε = σ^k`, the range of
`(ε* − 1)` is contained in the range of `(σ* − 1)`. -/
theorem range_pull_deckMor_pow_sub_one_le (σ : ↥(deck G f)) (k : ℕ) :
    ((A.pull (deckMor G f (σ ^ k))) - AddMonoidHom.id (A.obj X)).range ≤
      ((A.pull (deckMor G f σ)) - AddMonoidHom.id (A.obj X)).range := by
  classical
  rintro b ⟨a, rfl⟩
  let T : A.obj X → A.obj X := fun z => A.pull (deckMor G f σ) z
  have htele : ∀ (F : A.obj X → A.obj X) (m : ℕ),
      (∑ i ∈ Finset.range m, F^[i + 1] a) - (∑ i ∈ Finset.range m, F^[i] a) =
        F^[m] a - a := by
    intro F m
    induction m with
    | zero => simp [Function.iterate_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h2 : (∑ i ∈ Finset.range m, F^[i + 1] a) + F^[m + 1] a -
          ((∑ i ∈ Finset.range m, F^[i] a) + F^[m] a) =
          ((∑ i ∈ Finset.range m, F^[i + 1] a) - (∑ i ∈ Finset.range m, F^[i] a)) +
            (F^[m + 1] a - F^[m] a) := by abel
      rw [h2, ih]
      abel
  refine ⟨∑ i ∈ Finset.range k, T^[i] a, ?_⟩
  have hsub : ∀ (g₁ g₂ : A.obj X →+ A.obj X) (z : A.obj X),
      (g₁ - g₂) z = g₁ z - g₂ z := fun _ _ _ => rfl
  rw [hsub, hsub, pull_deckMor_pow_apply A f σ k a]
  have hmap : A.pull (deckMor G f σ) (∑ i ∈ Finset.range k, T^[i] a) =
      ∑ i ∈ Finset.range k, T^[i + 1] a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (Function.iterate_succ_apply' T i a).symm
  rw [hmap]
  exact htele T k

/-- The deck group of a Galois map acts freely and transitively on each
fiber, so `#deck = fiber cardinality`. -/
theorem deck_card_eq_fiber (f : X ⟶ Y) (hG : IsGaloisMap G f) (y : Y.carrier) :
    Nat.card ↥(deck G f) = Nat.card {a : X.carrier // f.1 a = y} := by
  classical
  obtain ⟨hX, hY, hgal⟩ := hG
  obtain ⟨a, ha⟩ := IV_6_ex20.connectedMap_surjective G hX hY f y
  have hmem : ∀ e : ↥(deck G f), f.1 (e.1 a) = y := fun e => by
    have h := e.2.2 a
    rw [h, ha]
  -- freeness: a deck transformation fixing one point is the identity
  have hfree : ∀ e : ↥(deck G f), (e : Equiv.Perm X.carrier) a = a → e = 1 := by
    intro e hfa
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    obtain ⟨σ, hσx⟩ := hX.2 a x
    rw [← hσx]
    show (e : Equiv.Perm X.carrier) (σ • a) = σ • a
    rw [e.2.1, hfa]
  apply Nat.card_congr
  apply Equiv.ofBijective (fun e => (⟨e.1 a, hmem e⟩ : {a : X.carrier // f.1 a = y}))
  constructor
  · intro e₁ e₂ h12
    have h1 : (e₁ : ↥(deck G f)).1 a = (e₂ : ↥(deck G f)).1 a :=
      congrArg Subtype.val h12
    have hfix : ((e₂⁻¹ * e₁ : ↥(deck G f)) : Equiv.Perm X.carrier) a = a := by
      show ((e₂⁻¹ : ↥(deck G f)).1 * (e₁ : ↥(deck G f)).1) a = a
      rw [Equiv.Perm.mul_apply, h1]
      show ((e₂ : ↥(deck G f)).1)⁻¹ ((e₂ : ↥(deck G f)).1 a) = a
      rw [Equiv.Perm.inv_def]
      exact Equiv.symm_apply_apply _ _
    have := hfree (e₂⁻¹ * e₁) hfix
    exact (inv_mul_eq_one.mp this).symm
  · intro b
    obtain ⟨e, he, heab⟩ := hgal a b.1 (ha.trans b.2.symm)
    refine ⟨⟨e, he⟩, ?_⟩
    apply Subtype.ext
    exact heab

/-- For a cyclic deck group, `#(deck)^ab = #deck`. -/
theorem card_abelianization_deck_eq (f : X ⟶ Y) (σ : ↥(deck G f))
    (hσ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σ ^ k) :
    Nat.card (Abelianization ↥(deck G f)) = Nat.card ↥(deck G f) := by
  -- cyclic ⟹ abelian ⟹ commutator subgroup trivial ⟹ abelianization = group
  have hab : ∀ a b : ↥(deck G f), a * b = b * a := by
    intro a b
    obtain ⟨i, rfl⟩ := hσ a
    obtain ⟨j, rfl⟩ := hσ b
    rw [← pow_add, ← pow_add, add_comm]
  have hcenter : Subgroup.center ↥(deck G f) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [Subgroup.mem_center_iff]
    intro g
    exact hab g x
  have hcom : commutator ↥(deck G f) = ⊥ :=
    (commutator_eq_bot_iff_center_eq_top (G := ↥(deck G f))).mpr hcenter
  have h1 : Nat.card (Abelianization ↥(deck G f)) =
      (commutator ↥(deck G f)).index := by
    rw [Subgroup.index_eq_card]
    rfl
  rw [h1, hcom]
  exact Subgroup.index_bot

/-- The strengthened hypothesis implies the book's cyclic one: if the deck
group is cyclic with generator `σ`, the norm-relations subgroup is generated
by the single term `(σ* − 1)`, and `#deck^ab = #deck = fiber cardinality`. -/
theorem hyp19All_imp_hyp19 (A : GModulation G) (h : Hyp19All G A) :
    Hyp19 G A := by
  intro X Y f hf σ hσ y
  obtain ⟨hidx, hker⟩ := h X Y f hf
  refine ⟨?_, ?_⟩
  · rw [hidx, card_abelianization_deck_eq f σ hσ]
    exact deck_card_eq_fiber f hf y
  · rw [hker]
    apply le_antisymm
    · apply iSup_le
      intro ε
      obtain ⟨k, rfl⟩ := hσ ε
      exact range_pull_deckMor_pow_sub_one_le A f σ k
    · exact le_iSup (fun ε : ↥(deck G f) =>
        ((A.pull (deckMor G f ε)) - AddMonoidHom.id (A.obj X)).range) σ

end Compatibility


end LeanNTBench.ClassField.Sec6B.IV_6_ex19

/- Reused from NT0319LLevelIso.lean (Laplace worker). -/


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# NT-0319 (Laplace worker): the level-isomorphism layer for the V2 repair

The canonical reciprocity homomorphism of Exercise 18
(`r : deck(f) →* Multiplicative (A(Y) ⧸ f_* A(X))`, see
`Common.ClassField.ModulationReciprocity.IsReciprocity` and the integrated
Ex 18 solution) takes values in an abelian group, hence factors through the
abelianization of the deck group.  This file proves the counting half of the
level isomorphisms needed by the V2 repair of Ex 20:

* `reciprocityLift` — the factorization `deck(f)^ab →* Multiplicative (A(Y)/N)`;
* `reciprocityLift_bijective_of_surjective` — under the V2 index hypothesis
  `(f_*).range.index = #(deck)^ab`, surjectivity of `r` implies bijectivity of
  the lift (equal finite cardinals);
* `range_index_eq_card_abelianization_of_bijective` — conversely, bijectivity
  of the lift FORCES the index hypothesis (so the V2 index clause is exactly
  the iso content, given surjectivity);
* `levelIso` — the packaged `MulEquiv` `deck(f)^ab ≃* Multiplicative (A(Y)/N)`.

The remaining positive content for the V2 proof (NOT in this file): (i)
surjectivity of the Ex-18 reciprocity map from Hyp18 (unit-norm coverage +
valuation separation — the class-formation argument); (ii) the tower/transfer
compatibility of the level isomorphisms (Neukirch §5 Prop. 5.8/5.9 in the
modulation setting) feeding `NormQuotientComparisonData.pull/push`;
(iii) the continuity/separation fields.  See NT0319LRepairV2-README.md.
-/

namespace NT0319L

open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)

section LevelIso

/-- The deck group of a map of finite `G`-sets is finite. -/
instance deck_finite : Finite ↥(deck G f) :=
  Finite.of_injective (fun e : ↥(deck G f) => (e : Equiv.Perm X.carrier))
    Subtype.coe_injective

/-- The abelianization of the deck group is finite. -/
instance deckAbelianization_finite : Finite (Abelianization ↥(deck G f)) := by
  apply Finite.of_surjective (Abelianization.of (G := ↥(deck G f)))
  intro y
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (commutator ↥(deck G f)) y
  exact ⟨x, hx⟩

/-- Any homomorphism from the deck group to the multiplicative norm quotient
factors through the abelianization (the target is commutative). -/
noncomputable def reciprocityLift
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range)) :
    Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range) :=
  Abelianization.lift r

/-- The lift computes as `r` on generator classes. -/
theorem reciprocityLift_of
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (σ : ↥(deck G f)) :
    reciprocityLift A f r (Abelianization.of σ) = r σ :=
  Abelianization.lift_apply_of r σ

/-- The lift is surjective iff the original map is. -/
theorem reciprocityLift_surjective
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hsurj : Function.Surjective r) :
    Function.Surjective (reciprocityLift A f r) := by
  intro y
  obtain ⟨σ, hσ⟩ := hsurj y
  exact ⟨Abelianization.of σ, by rw [reciprocityLift_of, hσ]⟩

/-- **The level isomorphism, counting direction**: under the index hypothesis
(the V2 clause), a surjective reciprocity map induces an isomorphism
`deck(f)^ab ≅ A(Y)/f_*A(X)`. -/
theorem reciprocityLift_bijective_of_surjective
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hsurj : Function.Surjective r)
    (hidx : (A.push f).range.index = Nat.card (Abelianization ↥(deck G f))) :
    Function.Bijective (reciprocityLift A f r) := by
  classical
  have hsurj' := reciprocityLift_surjective A f r hsurj
  -- finiteness of the quotient from the index being a finite card
  have hcard_eq : Nat.card (A.obj Y ⧸ (A.push f).range) =
      Nat.card (Abelianization ↥(deck G f)) := by
    rw [← AddSubgroup.index_eq_card]
    exact hidx
  have hpos : Nat.card (A.obj Y ⧸ (A.push f).range) ≠ 0 := by
    rw [hcard_eq]
    exact Nat.card_pos.ne'
  haveI : Finite (A.obj Y ⧸ (A.push f).range) := Nat.finite_of_card_ne_zero hpos
  haveI : Fintype (Abelianization ↥(deck G f)) := Fintype.ofFinite _
  haveI : Fintype (A.obj Y ⧸ (A.push f).range) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨hsurj', by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard_eq.symm⟩

/-- The packaged level isomorphism. -/
noncomputable def levelIso
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hsurj : Function.Surjective r)
    (hidx : (A.push f).range.index = Nat.card (Abelianization ↥(deck G f))) :
    Abelianization ↥(deck G f) ≃* Multiplicative (A.obj Y ⧸ (A.push f).range) :=
  MulEquiv.ofBijective (reciprocityLift A f r)
    (reciprocityLift_bijective_of_surjective A f r hsurj hidx)

/-- The level isomorphism computes as `r` on generator classes. -/
theorem levelIso_of
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hsurj : Function.Surjective r)
    (hidx : (A.push f).range.index = Nat.card (Abelianization ↥(deck G f)))
    (σ : ↥(deck G f)) :
    levelIso A f r hsurj hidx (Abelianization.of σ) = r σ := by
  show reciprocityLift A f r (Abelianization.of σ) = r σ
  exact reciprocityLift_of A f r σ

/-- **Necessity**: if the lift is bijective, the index hypothesis HOLDS — so
given a surjective reciprocity map, the V2 index clause is exactly the level
isomorphism. -/
theorem range_index_eq_card_abelianization_of_bijective
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hbij : Function.Bijective (reciprocityLift A f r)) :
    (A.push f).range.index = Nat.card (Abelianization ↥(deck G f)) := by
  rw [AddSubgroup.index_eq_card]
  exact (Nat.card_congr (MulEquiv.ofBijective (reciprocityLift A f r) hbij).toEquiv).symm

/-- The level isomorphism directly from the V2 hypothesis: under `Hyp19All`,
any surjective deck-group reciprocity hom induces the level isomorphism
`deck(f)^ab ≅ A(Y)/f_*A(X)`. -/
theorem reciprocityLift_bijective_of_hyp19All
    (h19 : LeanNTBench.ClassField.Sec6B.IV_6_ex19.Hyp19All G A)
    (hf : IsGaloisMap G f)
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hsurj : Function.Surjective r) :
    Function.Bijective (reciprocityLift A f r) :=
  reciprocityLift_bijective_of_surjective A f r hsurj (h19 X Y f hf).1

end LevelIso



end NT0319L


/-! NT0318 round-3 independently rechecked proof development.
This file has no proof of the benchmark statement. All reused attributions are retained. -/

/- Inlined, preserving attribution, from .workspace/tmp/NT0318FiniteAbelianCyclicQuotient.lean. -/
section NT0318Inline0

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19

theorem finiteAbelian_exists_cyclic_proper_quotient
    {D : Type*} [CommGroup D] [Finite D]
    (hcard : Nat.card D ≠ 1) :
    ∃ K : Subgroup D, K ≠ ⊤ ∧ IsCyclic (D ⧸ K) := by
  have hnontrivial : Nontrivial D := by
    by_contra h
    haveI : Subsingleton D := not_nontrivial_iff_subsingleton.mp h
    exact hcard (Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance, ⟨1⟩⟩)
  letI : Finite (Subgroup D) := Finite.of_injective
    (fun H : Subgroup D => (H : Set D)) (fun _ _ h => SetLike.coe_injective h)
  obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (α := Subgroup D)
  haveI : K.Normal := Subgroup.normal_of_comm K
  have hqnontrivial : Nontrivial (D ⧸ K) := by
    by_contra h
    haveI : Subsingleton (D ⧸ K) := not_nontrivial_iff_subsingleton.mp h
    apply hK.ne_top
    apply top_unique
    intro a _
    have heq : QuotientGroup.mk' K a = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff _).mp heq
  have hsimple : IsSimpleGroup (D ⧸ K) := by
    apply IsSimpleGroup.mk
    intro L hL
    let J : Subgroup D := L.comap (QuotientGroup.mk' K)
    have hKJ : K ≤ J := by
      intro k hk
      change QuotientGroup.mk' K k ∈ L
      have heq : QuotientGroup.mk' K k = 1 :=
        (QuotientGroup.eq_one_iff _).2 hk
      exact heq ▸ L.one_mem
    have hcoatom : K = J ∨ J = ⊤ := by
      rcases eq_or_lt_of_le hKJ with h | h
      · exact Or.inl h
      · exact Or.inr ((hK.lt_iff).mp h)
    rcases hcoatom with hJ | hJ
    · left
      have : L = (⊥ : Subgroup (D ⧸ K)) := by
        apply Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
        simpa [J, hJ]
      exact this
    · right
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
      simpa [J, hJ]
  letI : IsSimpleGroup (D ⧸ K) := hsimple
  exact ⟨K, hK.ne_top, inferInstance⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline0

/- Inlined, preserving attribution, from .workspace/tmp/NT0318ReciprocityIntermediateCoverCompatibility.lean. -/
section NT0318Inline1

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Push along the second map of a tower descends to the norm quotients. -/
def towerNormQuotientPush (A : GModulation G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.obj Y ⧸ (A.push f).range) →+
      (A.obj Z ⧸ (A.push (f ≫ g)).range) :=
  QuotientAddGroup.map _ _ (A.push g) (by
    rintro b ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [A.push_comp]
    rfl)

@[simp] theorem towerNormQuotientPush_mk (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) (b : A.obj Y) :
    towerNormQuotientPush G A f g (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (A.push g b) := rfl

theorem towerNormQuotientPush_smul (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (q : A.obj Y ⧸ (A.push f).range) :
    towerNormQuotientPush G A f g (n • q) =
      n • towerNormQuotientPush G A f g q := map_nsmul _ _ _

/-- A deck transformation over the intermediate cover also acts over the base. -/
def deckTowerIncl {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ↥(deck G f) →* ↥(deck G (f ≫ g)) where
  toFun ε := ⟨ε.1, ε.2.1, fun a => by
    change g.1 (f.1 (ε.1 a)) = g.1 (f.1 a)
    rw [ε.2.2 a]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem deckTowerIncl_apply {X Y Z : BSet G} (f : X ⟶ Y)
    (g : Y ⟶ Z) (ε : ↥(deck G f)) (x : X.carrier) :
    (deckTowerIncl G f g ε).1 x = ε.1 x := rfl

/-- The same prime element witnesses reciprocity for both covers whenever
its degree condition holds at the two base points. -/
theorem specifiedReciprocity_tower_value
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (r_f : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (r_fg : ↥(deck G (f ≫ g)) →*
      Multiplicative (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (hr_f : IsReciprocity G d hd Zmod ιZ A v f r_f)
    (hr_fg : IsReciprocity G d hd Zmod ιZ A v (f ≫ g) r_fg)
    (x : X.carrier) (ε : ↥(deck G f)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (hε : ε.val x = σ • x)
    (hdegY : ∃ n : ℕ, 0 < n ∧
      d σ = ((n * absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (hdegZ : ∃ n : ℕ, 0 < n ∧
      d σ = ((n * absoluteDegree G d ((f ≫ g).1 x) : ℕ) : ZHatModel))
    (S : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hSigma : S.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (π : A.obj (quotObj G S S.isOpen))
    (hπ : ιZ (quotObj G S S.isOpen) (quotient_connected G S)
      (v.app (quotObj G S S.isOpen) π) = 1) :
    Multiplicative.ofAdd (towerNormQuotientPush G A f g
      (Multiplicative.toAdd (r_f ε))) =
      r_fg (deckTowerIncl G f g ε) := by
  have hSf : S.toSubgroup ≤ MulAction.stabilizer G ((f ≫ g).1 x) :=
    le_trans hS (stabilizer_le_map G g (f.1 x))
  have hσf : σ ∈ MulAction.stabilizer G ((f ≫ g).1 x) :=
    (stabilizer_le_map G g (f.1 x)) hσ
  have hpoint : quotientPointMor G S S.isOpen (f.1 x) hS ≫ g =
      quotientPointMor G S S.isOpen ((f ≫ g).1 x) hSf := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ a =>
      change g.1 (a • f.1 x) = a • g.1 (f.1 x)
      exact g.2 a (f.1 x)
  have hfirst := hr_f x ε σ hσ hε hdegY S hS hSigma π hπ
  have hsecond := hr_fg x (deckTowerIncl G f g ε) σ hσf hε
    hdegZ S hSf hSigma π hπ
  rw [hfirst, toAdd_ofAdd, towerNormQuotientPush_mk,
    hsecond]
  congr 1
  rw [← hpoint]
  exact congrArg QuotientAddGroup.mk
    (DFunLike.congr_fun (A.push_comp _ _) π).symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19





end NT0318Inline1

/- Inlined, preserving attribution, from .workspace/tmp/NT0318GenericDeckTowerProjection.lean. -/
section NT0318Inline2

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem deck_eq_of_point {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (x : X.carrier)
    (ε η : ↥(deck G f)) (h : ε.1 x = η.1 x) : ε = η := by
  apply Subtype.ext
  ext a
  obtain ⟨σ, rfl⟩ := hX.2 x a
  simpa [ε.2.1, η.2.1] using congrArg (fun t => σ • t) h

private theorem deck_proj_exists {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hX : IsConn G X)
    (hg : IsGaloisMap G g) (x : X.carrier)
    (ε : ↥(deck G (f ≫ g))) :
    ∃! η : ↥(deck G g), ∀ a : X.carrier, η.1 (f.1 a) = f.1 (ε.1 a) := by
  have hbase : g.1 (f.1 x) = g.1 (f.1 (ε.1 x)) := by
    exact (ε.2.2 x).symm
  obtain ⟨e, he, heval⟩ := hg.2.2 (f.1 x) (f.1 (ε.1 x)) hbase
  let η : ↥(deck G g) := ⟨e, he⟩
  refine ⟨η, ?_, ?_⟩
  · intro a
    obtain ⟨σ, rfl⟩ := hX.2 x a
    change e (f.1 (σ • x)) = f.1 (ε.1 (σ • x))
    rw [f.2, he.1, ε.2.1, f.2, heval]
  · intro η' hη'
    apply deck_eq_of_point G g hg.1 (f.1 x) η' η
    exact (hη' x).trans heval.symm

/-- The actual deck projection in a Galois tower, characterized pointwise. -/
noncomputable def deckTowerProjection {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsGaloisMap G (f ≫ g))
    (hg : IsGaloisMap G g) :
    ↥(deck G (f ≫ g)) →* ↥(deck G g) := by
  let x : X.carrier := Classical.choice hfg.1.1
  let p (ε : ↥(deck G (f ≫ g))) : ↥(deck G g) :=
    Classical.choose (deck_proj_exists G f g hfg.1 hg x ε)
  have hp (ε : ↥(deck G (f ≫ g))) (a : X.carrier) :
      (p ε).1 (f.1 a) = f.1 (ε.1 a) :=
    (Classical.choose_spec (deck_proj_exists G f g hfg.1 hg x ε)).1 a
  refine { toFun := p, map_one' := ?_, map_mul' := ?_ }
  · apply deck_eq_of_point G g hg.1 (f.1 x)
    simpa using hp 1 x
  · intro ε η
    apply deck_eq_of_point G g hg.1 (f.1 x)
    change (p (ε * η)).1 (f.1 x) = ((p ε) * (p η)).1 (f.1 x)
    rw [hp]
    change f.1 ((ε * η).1 x) = (p ε).1 ((p η).1 (f.1 x))
    rw [hp]
    rw [hp]
    rfl

/-- The projection agrees pointwise with the two tower actions. -/
theorem deckTowerProjection_apply {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsGaloisMap G (f ≫ g))
    (hg : IsGaloisMap G g) (ε : ↥(deck G (f ≫ g))) (a : X.carrier) :
    (deckTowerProjection G f g hfg hg ε).1 (f.1 a) = f.1 (ε.1 a) := by
  exact (Classical.choose_spec
    (deck_proj_exists G f g hfg.1 hg (Classical.choice hfg.1.1) ε)).1 a

theorem deckTowerProjection_surjective {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsGaloisMap G (f ≫ g))
    (hg : IsGaloisMap G g) :
    Function.Surjective (deckTowerProjection G f g hfg hg) := by
  intro η
  let x : X.carrier := Classical.choice hfg.1.1
  obtain ⟨σ, hσ⟩ := hg.1.2 (f.1 x) (η.1 (f.1 x))
  let x' : X.carrier := σ • x
  have hx' : f.1 x' = η.1 (f.1 x) := by
    change f.1 (σ • x) = η.1 (f.1 x)
    rw [f.2, hσ]
  have hbase : (f ≫ g).1 x = (f ≫ g).1 x' := by
    change g.1 (f.1 x) = g.1 (f.1 x')
    rw [hx', η.2.2]
  obtain ⟨ε, hε, hpoint⟩ := hfg.2.2 x x' hbase
  refine ⟨⟨ε, hε⟩, ?_⟩
  apply deck_eq_of_point G g hg.1 (f.1 x)
  rw [deckTowerProjection_apply, hpoint, hx']

theorem deckTowerProjection_ker {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsGaloisMap G (f ≫ g))
    (hg : IsGaloisMap G g) :
    (deckTowerProjection G f g hfg hg).ker =
      (deckTowerIncl G f g).range := by
  ext ε
  constructor
  · intro hε
    have hfix : ∀ a : X.carrier, f.1 (ε.1 a) = f.1 a := by
      intro a
      have hp := deckTowerProjection_apply G f g hfg hg ε a
      rw [MonoidHom.mem_ker.mp hε] at hp
      simpa using hp.symm
    let εf : ↥(deck G f) := ⟨ε.1, ε.2.1, hfix⟩
    exact ⟨εf, rfl⟩
  · rintro ⟨εf, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply deck_eq_of_point G g hg.1 (f.1 (Classical.choice hfg.1.1))
    have hp := deckTowerProjection_apply G f g hfg hg
      (deckTowerIncl G f g εf) (Classical.choice hfg.1.1)
    simpa [deckTowerIncl, εf.2.2] using hp

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19






end NT0318Inline2

/- Inlined, preserving attribution, from .workspace/tmp/NT0318DeckFiberCard.lean. -/
section NT0318Inline3

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Evaluation identifies the deck group with any fiber of a Galois cover. -/
noncomputable def deckFiberEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    ↥(deck G f) ≃ {a : X.carrier // f.1 a = f.1 x} := by
  refine Equiv.ofBijective
    (fun ε : ↥(deck G f) =>
      (⟨ε.1 x, ε.2.2 x⟩ : {a : X.carrier // f.1 a = f.1 x})) ?_
  constructor
  · intro ε η he
    apply Subtype.ext
    ext a
    obtain ⟨σ, rfl⟩ := hf.1.2 x a
    have hpoint : ε.1 x = η.1 x := congrArg Subtype.val he
    simpa [ε.2.1, η.2.1] using congrArg (fun t => σ • t) hpoint
  · intro a
    obtain ⟨ε, hε, heval⟩ := hf.2.2 x a.1 a.2.symm
    exact ⟨⟨ε, hε⟩, Subtype.ext heval⟩

theorem deck_card_eq_fiber_card {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    Nat.card ↥(deck G f) =
      Nat.card {a : X.carrier // f.1 a = f.1 x} :=
  Nat.card_congr (deckFiberEquiv G f hf x)

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline3

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicDeckTower.lean. -/
section NT0318Inline4

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deckTowerIncl_injective {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Injective (deckTowerIncl G f g) := by
  intro ε η h
  apply Subtype.ext
  change ε.1 = η.1
  have h' := congrArg Subtype.val h
  exact h'

theorem cyclic_deck_tower
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    [IsCyclic ↥(deck G (f ≫ g))] :
    IsCyclic ↥(deck G f) ∧ IsCyclic ↥(deck G g) := by
  constructor
  · exact isCyclic_of_injective (deckTowerIncl G f g)
      (deckTowerIncl_injective G f g)
  · exact isCyclic_of_surjective (deckTowerProjection G f g hfg hg)
      (deckTowerProjection_surjective G f g hfg hg)

theorem finiteCyclicDeck_generator
    {X Y : BSet G} (f : X ⟶ Y)
    [IsCyclic ↥(deck G f)] :
    ∃ σ : ↥(deck G f), ∀ ε : ↥(deck G f),
      ∃ k : ℕ, ε = σ ^ k := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := ↥(deck G f))
  refine ⟨σ, ?_⟩
  intro ε
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  obtain ⟨k, hk⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hσ ε)
  exact ⟨k, hk.symm⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline4

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicDeckAbelianRow.lean. -/
section NT0318Inline5

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

theorem abelianization_exact_of_commutative
    {D E F : Type*} [CommGroup D] [CommGroup E] [CommGroup F]
    (i : D →* E) (p : E →* F)
    (hexact : p.ker = i.range) :
    Function.Exact (Abelianization.map i).toAdditive
      (Abelianization.map p).toAdditive := by
  intro e
  induction e using QuotientGroup.induction_on with
  | _ e =>
    constructor
    · intro he
      have hpe : p e = 1 := by
        change Abelianization.of (p e) = Abelianization.of (1 : F) at he
        exact (Abelianization.equivOfComm : F ≃* Abelianization F).injective he
      obtain ⟨d, hd⟩ : e ∈ i.range := by
        rw [← hexact]
        exact MonoidHom.mem_ker.mpr hpe
      refine ⟨Additive.ofMul (Abelianization.of d), ?_⟩
      change Abelianization.of (i d) = Abelianization.of e
      exact congrArg Abelianization.of hd
    · rintro ⟨d, hd⟩
      induction d using QuotientGroup.induction_on with
      | _ d =>
        have hdi : e = i d := by
          change Abelianization.of (i d) = Abelianization.of e at hd
          exact (Abelianization.equivOfComm : E ≃* Abelianization E).injective hd.symm
        rw [hdi]
        have hm : i d ∈ p.ker := by rw [hexact]; exact ⟨d, rfl⟩
        change Abelianization.of (p (i d)) = 1
        rw [MonoidHom.mem_ker.mp hm]
        rfl

theorem abelianization_map_surjective
    {D E : Type*} [Group D] [Group E]
    (p : D →* E) (hp : Function.Surjective p) :
    Function.Surjective (Abelianization.map p).toAdditive := by
  intro e
  induction e using QuotientGroup.induction_on with
  | _ e =>
    obtain ⟨d, rfl⟩ := hp e
    exact ⟨Additive.ofMul (Abelianization.of d), rfl⟩

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem cyclic_deck_abelian_row
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    [IsCyclic ↥(deck G (f ≫ g))] :
    Function.Exact
        (Abelianization.map (deckTowerIncl G f g)).toAdditive
        (Abelianization.map (deckTowerProjection G f g hfg hg)).toAdditive ∧
      Function.Surjective
        (Abelianization.map (deckTowerProjection G f g hfg hg)).toAdditive := by
  obtain ⟨hfcyc, hgcyc⟩ := cyclic_deck_tower G f g hfg hg
  letI : IsCyclic ↥(deck G f) := hfcyc
  letI : IsCyclic ↥(deck G g) := hgcyc
  letI : CommGroup ↥(deck G f) := IsCyclic.commGroup
  letI : CommGroup ↥(deck G g) := IsCyclic.commGroup
  letI : CommGroup ↥(deck G (f ≫ g)) := IsCyclic.commGroup
  exact ⟨abelianization_exact_of_commutative
      (deckTowerIncl G f g) (deckTowerProjection G f g hfg hg)
      (deckTowerProjection_ker G f g hfg hg),
    abelianization_map_surjective
      (deckTowerProjection G f g hfg hg)
      (deckTowerProjection_surjective G f g hfg hg)⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline5

/- Inlined, preserving attribution, from .workspace/tmp/NT0318PrimeDegreeToGeneralBijectivity.lean. -/
section NT0318Inline6

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The natural projection from the norm quotient of a composite to the
norm quotient of its upper cover. -/
def towerNormQuotientProjection (A : GModulation G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.obj Z ⧸ (A.push (f ≫ g)).range) →+
      (A.obj Z ⧸ (A.push g).range) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    rintro b ⟨a, rfl⟩
    refine ⟨A.push f a, ?_⟩
    rw [A.push_comp]
    rfl)

omit [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] in
@[simp] theorem towerNormQuotientProjection_mk (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) (b : A.obj Z) :
    towerNormQuotientProjection G A f g (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk b := rfl

omit [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] in
/-- The quotient sequence associated to a tower is right exact. -/
theorem towerNormQuotient_exact (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Exact (towerNormQuotientPush G A f g)
      (towerNormQuotientProjection G A f g) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | _ b =>
    constructor
    · intro hb
      rw [towerNormQuotientProjection_mk] at hb
      have hbrange : b ∈ (A.push g).range :=
        (QuotientAddGroup.eq_zero_iff b).mp hb
      obtain ⟨c, hc⟩ := hbrange
      refine ⟨QuotientAddGroup.mk c, ?_⟩
      exact congrArg QuotientAddGroup.mk hc
    · rintro ⟨a, ha⟩
      have h : QuotientAddGroup.mk b =
          towerNormQuotientPush G A f g a := ha.symm
      rw [h]
      induction a using QuotientAddGroup.induction_on with
      | _ c =>
        simp [towerNormQuotientProjection, towerNormQuotientPush]

omit [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] in
theorem towerNormQuotientProjection_surjective (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Surjective (towerNormQuotientProjection G A f g) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | _ b => exact ⟨QuotientAddGroup.mk b, rfl⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline6

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicTowerInjectivity.lean. -/
section NT0318Inline7

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The cardinal calculation giving injectivity of the lower norm map in a tower.
The three card hypotheses are provided by Hyp19 for cyclic covers.
The exact-sequence cardinal argument adapts the proof in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`. -/
theorem towerNormQuotientPush_injective_of_card
    (A : GModulation G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [Finite (A.obj Y ⧸ (A.push f).range)]
    [Finite (A.obj Z ⧸ (A.push (f ≫ g)).range)]
    [Finite (A.obj Z ⧸ (A.push g).range)]
    (hcard : Nat.card (A.obj Z ⧸ (A.push (f ≫ g)).range) =
      Nat.card (A.obj Y ⧸ (A.push f).range) *
        Nat.card (A.obj Z ⧸ (A.push g).range)) :
    Function.Injective (towerNormQuotientPush G A f g) := by
  let i := towerNormQuotientPush G A f g
  let p := towerNormQuotientProjection G A f g
  have hexact : p.ker = i.range :=
    (AddMonoidHom.exact_iff).1 (towerNormQuotient_exact G A f g)
  have hsurj : Function.Surjective p :=
    towerNormQuotientProjection_surjective G A f g
  have hmiddle :
      Nat.card (A.obj Z ⧸ (A.push (f ≫ g)).range) =
        Nat.card i.range * Nat.card (A.obj Z ⧸ (A.push g).range) := by
    calc
      Nat.card (A.obj Z ⧸ (A.push (f ≫ g)).range) =
          Nat.card p.ker * p.ker.index :=
        (AddSubgroup.card_mul_index p.ker).symm
      _ = Nat.card i.range * Nat.card p.range := by
        rw [AddSubgroup.index_ker, hexact]
      _ = Nat.card i.range *
          Nat.card (A.obj Z ⧸ (A.push g).range) := by
        have hpRange : p.range = ⊤ :=
          (AddMonoidHom.range_eq_top).2 hsurj
        rw [hpRange]
        simp
  have hpositive : 0 < Nat.card (A.obj Z ⧸ (A.push g).range) := Nat.card_pos
  have hcardRange :
      Nat.card (A.obj Y ⧸ (A.push f).range) = Nat.card i.range := by
    apply Nat.mul_right_cancel hpositive
    calc
      Nat.card (A.obj Y ⧸ (A.push f).range) *
          Nat.card (A.obj Z ⧸ (A.push g).range) =
          Nat.card (A.obj Z ⧸ (A.push (f ≫ g)).range) := hcard.symm
      _ = Nat.card i.range * Nat.card (A.obj Z ⧸ (A.push g).range) := hmiddle
  have hRangeBijective : Function.Bijective i.rangeRestrict :=
    (Nat.bijective_iff_surjective_and_card i.rangeRestrict).2
      ⟨AddMonoidHom.rangeRestrict_surjective i, hcardRange⟩
  intro x y hxy
  apply hRangeBijective.1
  exact Subtype.ext hxy

/-- Translation by a group element identifies the fibers of an equivariant map. -/
def fiberTranslate {X Y : BSet G} (f : X ⟶ Y)
    (σ : G) (y : Y.carrier) :
    {a : X.carrier // f.1 a = y} ≃
      {a : X.carrier // f.1 a = σ • y} where
  toFun a := ⟨σ • a.1, by rw [f.2, a.2]⟩
  invFun a := ⟨σ⁻¹ • a.1, by
    calc
      f.1 (σ⁻¹ • a.1) = σ⁻¹ • f.1 a.1 := f.2 _ _
      _ = σ⁻¹ • (σ • y) := congrArg _ a.2
      _ = y := inv_smul_smul σ y⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp

/-- The elementary fiber decomposition for a composite map. -/
def towerFiberEquiv {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (z : Z.carrier) :
    (Σ b : {b : Y.carrier // g.1 b = z},
      {a : X.carrier // f.1 a = b.1}) ≃
    {a : X.carrier // (f ≫ g).1 a = z} where
  toFun a := ⟨a.2.1, by change g.1 (f.1 a.2.1) = z; rw [a.2.2, a.1.2]⟩
  invFun a := ⟨⟨f.1 a.1, a.2⟩, ⟨a.1, rfl⟩⟩
  left_inv a := by
    rcases a with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    cases ha
    rfl
  right_inv a := by cases a; rfl

/-- Fibers multiply in a tower of connected finite G-sets. -/
theorem tower_fiber_card_mul {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hY : IsConn G Y) (x : X.carrier) :
    Nat.card {a : X.carrier // (f ≫ g).1 a = (f ≫ g).1 x} =
      Nat.card {a : X.carrier // f.1 a = f.1 x} *
        Nat.card {b : Y.carrier // g.1 b = g.1 (f.1 x)} := by
  classical
  let z : Z.carrier := (f ≫ g).1 x
  letI : Fintype {b : Y.carrier // g.1 b = z} := Fintype.ofFinite _
  letI : ∀ b : {b : Y.carrier // g.1 b = z},
      Fintype {a : X.carrier // f.1 a = b.1} := fun _ => Fintype.ofFinite _
  letI : Fintype {a : X.carrier // f.1 a = f.1 x} := Fintype.ofFinite _
  have hconst (b : {b : Y.carrier // g.1 b = z}) :
      Nat.card {a : X.carrier // f.1 a = b.1} =
        Nat.card {a : X.carrier // f.1 a = f.1 x} := by
    obtain ⟨σ, hσ⟩ := hY.2 (f.1 x) b.1
    exact Nat.card_congr (fiberTranslate G f σ (f.1 x)).symm ▸ by simp [hσ]
  calc
    Nat.card {a : X.carrier // (f ≫ g).1 a = z} =
        Nat.card (Σ b : {b : Y.carrier // g.1 b = z},
          {a : X.carrier // f.1 a = b.1}) :=
      Nat.card_congr (towerFiberEquiv G f g z).symm
    _ = ∑ b : {b : Y.carrier // g.1 b = z},
          Nat.card {a : X.carrier // f.1 a = b.1} := by
      simpa only [Nat.card_eq_fintype_card] using
        (Fintype.card_sigma (ι := {b : Y.carrier // g.1 b = z})
          (α := fun b => {a : X.carrier // f.1 a = b.1}))
    _ = Nat.card {a : X.carrier // f.1 a = f.1 x} *
          Nat.card {b : Y.carrier // g.1 b = z} := by
      simp_rw [hconst]
      simp [Nat.card_eq_fintype_card, mul_comm]

/-- Apply Hyp19 to all three cyclic covers in a tower. -/
theorem towerNormQuotientPush_injective_of_hyp19_card
    (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19 G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (σf : ↥(deck G f)) (hσf : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σf ^ k)
    (σg : ↥(deck G g)) (hσg : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σg ^ k)
    (σfg : ↥(deck G (f ≫ g)))
    (hσfg : ∀ ε : ↥(deck G (f ≫ g)), ∃ k : ℕ, ε = σfg ^ k)
    (x : X.carrier)
    (hdegree : Nat.card {a : X.carrier // (f ≫ g).1 a = (f ≫ g).1 x} =
      Nat.card {a : X.carrier // f.1 a = f.1 x} *
        Nat.card {b : Y.carrier // g.1 b = g.1 (f.1 x)}) :
    Function.Injective (towerNormQuotientPush G A f g) := by
  have hfcard := (h19 X Y f hf σf hσf (f.1 x)).1
  have hgcard := (h19 Y Z g hg σg hσg (g.1 (f.1 x))).1
  have hfgcard := (h19 X Z (f ≫ g) hfg σfg hσfg ((f ≫ g).1 x)).1
  letI : Nonempty {a : X.carrier // f.1 a = f.1 x} := ⟨⟨x, rfl⟩⟩
  letI : Nonempty {b : Y.carrier // g.1 b = g.1 (f.1 x)} := ⟨⟨f.1 x, rfl⟩⟩
  letI : Nonempty {a : X.carrier // (f ≫ g).1 a = (f ≫ g).1 x} := ⟨⟨x, rfl⟩⟩
  have hfpos : 0 < Nat.card {a : X.carrier // f.1 a = f.1 x} := Nat.card_pos
  have hgpos : 0 < Nat.card {b : Y.carrier // g.1 b = g.1 (f.1 x)} := Nat.card_pos
  have hfgpos :
      0 < Nat.card {a : X.carrier // (f ≫ g).1 a = (f ≫ g).1 x} := Nat.card_pos
  letI : Finite (A.obj Y ⧸ (A.push f).range) :=
    Nat.finite_of_card_ne_zero (by
      rw [← AddSubgroup.index_eq_card, hfcard]
      exact hfpos.ne')
  letI : Finite (A.obj Z ⧸ (A.push g).range) :=
    Nat.finite_of_card_ne_zero (by
      rw [← AddSubgroup.index_eq_card, hgcard]
      exact hgpos.ne')
  letI : Finite (A.obj Z ⧸ (A.push (f ≫ g)).range) :=
    Nat.finite_of_card_ne_zero (by
      rw [← AddSubgroup.index_eq_card, hfgcard]
      exact hfgpos.ne')
  apply towerNormQuotientPush_injective_of_card G A f g
  calc
    Nat.card (A.obj Z ⧸ (A.push (f ≫ g)).range) =
        Nat.card {a : X.carrier // (f ≫ g).1 a = (f ≫ g).1 x} := by
      simpa [AddSubgroup.index_eq_card] using hfgcard
    _ = Nat.card {a : X.carrier // f.1 a = f.1 x} *
        Nat.card {b : Y.carrier // g.1 b = g.1 (f.1 x)} := hdegree
    _ = Nat.card (A.obj Y ⧸ (A.push f).range) *
        Nat.card (A.obj Z ⧸ (A.push g).range) := by
      simpa [AddSubgroup.index_eq_card] using congrArg₂ (· * ·) hfcard.symm hgcard.symm

theorem towerNormQuotientPush_injective_of_hyp19
    (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19 G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (σf : ↥(deck G f)) (hσf : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σf ^ k)
    (σg : ↥(deck G g)) (hσg : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σg ^ k)
    (σfg : ↥(deck G (f ≫ g)))
    (hσfg : ∀ ε : ↥(deck G (f ≫ g)), ∃ k : ℕ, ε = σfg ^ k)
    (x : X.carrier) :
    Function.Injective (towerNormQuotientPush G A f g) :=
  towerNormQuotientPush_injective_of_hyp19_card G A h19 f g
    hf hg hfg σf hσf σg hσg σfg hσfg x
    (tower_fiber_card_mul G f g hg.1 x)

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline7

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianInductionBridge.lean. -/
section NT0318Inline8

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

/-- The diagram argument used in the cyclic and solvable induction. The two
rows are exact, the right vertical map has a lift at every point, and the
left lower arrow embeds. -/
theorem tower_reciprocity_bijective
    {B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
    (iB : B₁ →+ B₂) (pB : B₂ →+ B₃)
    (iC : C₁ →+ C₂) (pC : C₂ →+ C₃)
    (r₁ : B₁ →+ C₁) (r₂ : B₂ →+ C₂) (r₃ : B₃ →+ C₃)
    (hexactB : Function.Exact iB pB)
    (hexactC : Function.Exact iC pC)
    (hpB : Function.Surjective pB)
    (hiC : Function.Injective iC)
    (hleft : Function.Bijective r₁)
    (hright : Function.Bijective r₃)
    (hsquare₁ : r₂.comp iB = iC.comp r₁)
    (hsquare₂ : r₃.comp pB = pC.comp r₂) :
    Function.Bijective r₂ := by
  have hs₁ (a : B₁) : r₂ (iB a) = iC (r₁ a) :=
    DFunLike.congr_fun hsquare₁ a
  have hs₂ (b : B₂) : r₃ (pB b) = pC (r₂ b) :=
    DFunLike.congr_fun hsquare₂ b
  constructor
  · intro a b hab
    have hp : pB (a - b) = 0 := hright.1 (by
      have h := congrArg pC hab
      rw [map_sub, map_sub, hs₂, hs₂]
      simpa using sub_eq_zero.mpr (by simpa only [hs₂] using h))
    obtain ⟨c, hc⟩ := (hexactB (a - b)).1 hp
    have hi : iC (r₁ c) = 0 := by
      have h := congrArg r₂ hc
      have hr : r₂ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rw [hr, hs₁] at h
      exact h
    have hrc : r₁ c = 0 := hiC (hi.trans (map_zero iC).symm)
    have hc0 : c = 0 := hleft.1 (hrc.trans (map_zero r₁).symm)
    have hab0 : a - b = 0 := by rw [← hc, hc0, map_zero]
    exact sub_eq_zero.mp hab0
  · intro y
    obtain ⟨z, hz⟩ := hright.2 (pC y)
    obtain ⟨b, hb⟩ := hpB z
    have hker : pC (y - r₂ b) = 0 := by
      rw [map_sub, ← hs₂, hb, hz, sub_self]
    obtain ⟨c, hc⟩ := (hexactC (y - r₂ b)).1 hker
    obtain ⟨a, ha⟩ := hleft.2 c
    refine ⟨b + iB a, ?_⟩
    rw [map_add, hs₁, ha, hc]
    abel

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The quotient row in a tower becomes a short exact row when Hyp19 applies
to all three cyclic covers. -/
theorem cyclic_tower_norm_short_exact
    (A : GModulation G) (h19 : IV_6_ex19.Hyp19 G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (σf : ↥(deck G f)) (hσf : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σf ^ k)
    (σg : ↥(deck G g)) (hσg : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σg ^ k)
    (σfg : ↥(deck G (f ≫ g)))
    (hσfg : ∀ ε : ↥(deck G (f ≫ g)), ∃ k : ℕ, ε = σfg ^ k)
    (x : X.carrier) :
    Function.Injective (towerNormQuotientPush G A f g) ∧
      Function.Exact (towerNormQuotientPush G A f g)
        (towerNormQuotientProjection G A f g) ∧
      Function.Surjective (towerNormQuotientProjection G A f g) := by
  exact ⟨towerNormQuotientPush_injective_of_hyp19 G A h19 f g
      hf hg hfg σf hσf σg hσg σfg hσfg x,
    towerNormQuotient_exact G A f g,
    towerNormQuotientProjection_surjective G A f g⟩

/-- The induction step with the actual norm quotients. An abelian deck-group
tower supplies the top row and the reciprocity squares; Hyp19 supplies the
injective lower arrow, while the lower exactness is Mackey-independent. -/
theorem cyclic_tower_reciprocity_bijective
    (A : GModulation G) (h19 : IV_6_ex19.Hyp19 G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (σf : ↥(deck G f)) (hσf : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σf ^ k)
    (σg : ↥(deck G g)) (hσg : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σg ^ k)
    (σfg : ↥(deck G (f ≫ g)))
    (hσfg : ∀ ε : ↥(deck G (f ≫ g)), ∃ k : ℕ, ε = σfg ^ k)
    (x : X.carrier)
    {B₁ B₂ B₃ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    (iB : B₁ →+ B₂) (pB : B₂ →+ B₃)
    (r₁ : B₁ →+ (A.obj Y ⧸ (A.push f).range))
    (r₂ : B₂ →+ (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (r₃ : B₃ →+ (A.obj Z ⧸ (A.push g).range))
    (hexactB : Function.Exact iB pB)
    (hpB : Function.Surjective pB)
    (hleft : Function.Bijective r₁)
    (hright : Function.Bijective r₃)
    (hsquare₁ : r₂.comp iB =
      (towerNormQuotientPush G A f g).comp r₁)
    (hsquare₂ : r₃.comp pB =
      (towerNormQuotientProjection G A f g).comp r₂) :
    Function.Bijective r₂ := by
  obtain ⟨hi, he, _⟩ := cyclic_tower_norm_short_exact G A h19 f g
    hf hg hfg σf hσf σg hσg σfg hσfg x
  exact tower_reciprocity_bijective iB pB
    (towerNormQuotientPush G A f g)
    (towerNormQuotientProjection G A f g)
    r₁ r₂ r₃ hexactB he hpB hi hleft hright hsquare₁ hsquare₂

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19





end NT0318Inline8

/- Inlined, preserving attribution, from Common/ClassField/Norm.lean. -/
section NT0318Inline9
/-
Copyright (c) 2026 Naganori Yamaguchi. All rights reserved.
Released under Apache 2.0 license.
Adapted from ClassFieldTheory.AbstractClassFieldTheory.Degree.Norm,
https://github.com/n-yamaguchi-0729/ClassFieldTheory
commit 7713795234690681b4406ae198b07aa95e82716a.
The adaptation uses multiplicative modules and plain subgroups, and is
independently checked against this repository's Lean 4.29.1 toolchain.
-/

/-! Actual coset-product norms between fixed subgroups, including non-Galois
extensions. Only well-definedness of the maps is proved here. -/

namespace LeanNTBench.ClassField

noncomputable section

variable (G A : Type*) [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- Fixed elements under a subgroup of the acting group. -/
def fixedSubgroup (H : Subgroup G) : Subgroup A where
  carrier := {a | ∀ h : H, (h : G) • a = a}
  one_mem' := by simp
  mul_mem' ha hb := by intro h; simp [smul_mul', ha h, hb h]
  inv_mem' ha := by intro h; simp [smul_inv', ha h]

/-- The action of a coset on an element fixed by the smaller subgroup. -/
def cosetAction (H L : Subgroup G) (hLH : L ≤ H) (a : fixedSubgroup G A L)
    (q : H ⧸ L.subgroupOf H) : A :=
  Quotient.liftOn' q (fun h : H => (h : G) • a.val) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ L.subgroupOf H := QuotientGroup.leftRel_apply.mp hxy
    let l : L := ⟨((x⁻¹ * y : H) : G), hmem⟩
    have hy : y = x * ⟨l.val, hLH l.property⟩ := by
      apply Subtype.ext
      simp [l]
    rw [hy]
    change (x : G) • a.val = ((x : G) * l.val) • a.val
    rw [mul_smul, a.property l])

@[simp] theorem cosetAction_mk (H L : Subgroup G) (hLH : L ≤ H)
    (a : fixedSubgroup G A L) (h : H) :
    cosetAction G A H L hLH a (QuotientGroup.mk h) = (h : G) • a.val := rfl

/-- Coset-product norm, before restricting its target to fixed elements. -/
def normValue (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) : A := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  exact ∏ q, cosetAction G A H L hLH a q

private def cosetLeftEquiv (H L : Subgroup G) (h : H) :
    (H ⧸ L.subgroupOf H) ≃ (H ⧸ L.subgroupOf H) where
  toFun q := h • q
  invFun q := h⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp

/-- The product lies in the fixed subgroup of the base. -/
theorem normValue_fixed (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] (a : fixedSubgroup G A L) (h : H) :
    (h : G) • normValue G A H L hLH a = normValue G A H L hLH a := by
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  have ht (q : H ⧸ L.subgroupOf H) :
      (h : G) • cosetAction G A H L hLH a q =
        cosetAction G A H L hLH a (cosetLeftEquiv G H L h q) := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (h : G) • ((x : G) • a.val) = ((h : G) * (x : G)) • a.val
      exact (mul_smul _ _ _).symm
  unfold normValue
  simp_rw [Finset.smul_prod', ht]
  exact (cosetLeftEquiv G H L h).prod_comp (cosetAction G A H L hLH a)

/-- The genuine finite relative norm on fixed subgroups. -/
def relativeNorm (H L : Subgroup G) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] : fixedSubgroup G A L →* fixedSubgroup G A H where
  toFun a := ⟨normValue G A H L hLH a, normValue_fixed G A H L hLH a⟩
  map_one' := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    unfold normValue
    change (∏ q, cosetAction G A H L hLH 1 q) = 1
    apply Finset.prod_eq_one
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp
  map_mul' a b := by
    apply Subtype.ext
    letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
    change (∏ q, cosetAction G A H L hLH (a * b) q) =
      (∏ q, cosetAction G A H L hLH a q) * (∏ q, cosetAction G A H L hLH b q)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ x => simp [smul_mul']

end
end LeanNTBench.ClassField

end NT0318Inline9

/- Inlined, preserving attribution, from Common/ClassField/PValuation.lean. -/
section NT0318Inline10

/-! The pro-P valuation data in Neukirch IV.5 Exercise 2. Norms are actual
coset products. Relative valuations are normalized by the base valuation;
reciprocity is not part of these definitions. -/

namespace LeanNTBench.ClassField

noncomputable section

instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev ZP (P : Set Nat.Primes) := ∀ p : P, ℤ_[(p : Nat.Primes).1]

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

abbrev Fixed (H : OpenSubgroup G) := fixedSubgroup G A H.toSubgroup

/-- Norm for an inclusion of open subgroups, hence a finite abstract extension. -/
def openNorm (L H : OpenSubgroup G) (h : L ≤ H) : Fixed (A := A) L →* Fixed (A := A) H :=
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  relativeNorm G A H.toSubgroup L.toSubgroup h

/-- The residue degree determined by the actual degree homomorphism. -/
def residueDegree {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (H : OpenSubgroup G) : ℕ := (H.toSubgroup.map d).index

/-- Discrete continuity of the coefficient action is the convention in the
book's term `G-module`. -/
def IsDiscreteModule : Prop := ∀ a : A, IsOpen {g : G | g • a = a}

/-- A Henselian P-valuation, with the indexed valuations fixed by their
normalization against the base valuation. The norm map is not a data field. -/
structure PValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : ∀ H : OpenSubgroup G, Fixed (A := A) H →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation ⊤ a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation ⊤ a = Multiplicative.ofAdd (m : ZP P) * (valuation ⊤ b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation ⊤ b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation ⊤).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation ⊤ b) ^ residueDegree d H)
  normalized : ∀ (H : OpenSubgroup G) (a : Fixed (A := A) H),
    (valuation H a) ^ residueDegree d H = valuation ⊤ (openNorm H ⊤ le_top a)

/-- The cyclic unit-cohomology condition for unramified extensions, written
as norm surjectivity and the norm-one/coboundary condition. -/
def UnitCohomologyVanishes {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (v : PValuation (A := A) P d) : Prop :=
  ∀ (H L : OpenSubgroup G) (h : L ≤ H),
    (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
    H.toSubgroup ⊓ d.ker ≤ L.toSubgroup →
    ∀ st : H, d st = Multiplicative.ofAdd (residueDegree d H : ZP P) →
      (∀ u : Fixed (A := A) H, v.valuation H u = 1 →
        ∃ w : Fixed (A := A) L, v.valuation L w = 1 ∧ openNorm L H h w = u) ∧
      (∀ w : Fixed (A := A) L, v.valuation L w = 1 → openNorm L H h w = 1 →
        ∃ a : Fixed (A := A) L, v.valuation L a = 1 ∧
          (w : A) = (st : G) • (a : A) * (a : A)⁻¹)

end
end LeanNTBench.ClassField

end NT0318Inline10

/- Inlined, preserving attribution, from Common/ClassField/BasePValuation.lean. -/
section NT0318Inline11

/-! Construct the indexed valuations from the single base valuation in the source. -/
namespace LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The single Henselian valuation specified in Neukirch IV.5 Exercise 2.
Relative valuations are derived below, not additional input. -/
structure BasePValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : Fixed (A := A) (⊤ : OpenSubgroup G) →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation a = Multiplicative.ofAdd (m : ZP P) * (valuation b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation b) ^ residueDegree d H)

variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem residueDegree_ne_zero (hd : Function.Surjective d) (H : OpenSubgroup G) :
    residueDegree d H ≠ 0 := by
  exact ne_zero_of_dvd_ne_zero H.toSubgroup.index_ne_zero_of_finite
    (H.toSubgroup.index_map_dvd hd)

theorem zp_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : Multiplicative (ZP P) => x ^ n) := by
  exact pow_left_injective hn

@[simp] theorem openNorm_self (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    openNorm H H le_rfl a = a := by
  have hs : H.toSubgroup.subgroupOf H.toSubgroup = ⊤ := by ext x; simp
  letI : Finite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; infer_instance
  letI := Fintype.ofFinite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup H.toSubgroup le_rfl a = a.val
  unfold normValue
  haveI : Subsingleton (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; exact QuotientGroup.subsingleton_quotient_top
  trans cosetAction G A H.toSubgroup H.toSubgroup le_rfl a (QuotientGroup.mk (1 : H))
  · exact Fintype.prod_subsingleton _ _
  · change (1 : G) • (a : A) = a
    exact one_smul G _

namespace BasePValuation
variable (v : BasePValuation (A := A) P d)

theorem exists_normalized (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    ∃ x : Multiplicative (ZP P), x ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) := by
  have h : v.valuation (openNorm H ⊤ le_top a) ∈
      Set.range ((v.valuation).comp (openNorm H ⊤ le_top)) := ⟨a, rfl⟩
  rw [v.norm_image] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨v.valuation b, hb⟩

/-- Division of the base valuation of the norm by the actual residue degree. -/
def normalizedValue (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    Multiplicative (ZP P) := (v.exists_normalized H a).choose

theorem normalizedValue_spec (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    v.normalizedValue H a ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) :=
  (v.exists_normalized H a).choose_spec

/-- The relative valuation is a homomorphism by uniqueness of division. -/
def normalizedHom (hd : Function.Surjective d) (H : OpenSubgroup G) :
    Fixed (A := A) H →* Multiplicative (ZP P) where
  toFun := v.normalizedValue H
  map_one' := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    simp [v.normalizedValue_spec]
  map_mul' a b := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    dsimp only
    rw [mul_pow, v.normalizedValue_spec, v.normalizedValue_spec,
      v.normalizedValue_spec, map_mul, map_mul]

@[simp] theorem normalizedHom_top (hd : Function.Surjective d)
    (a : Fixed (A := A) (⊤ : OpenSubgroup G)) :
    v.normalizedHom hd ⊤ a = v.valuation a := by
  have hf : residueDegree d (⊤ : OpenSubgroup G) = 1 := by
    unfold residueDegree
    have hmap : (⊤ : Subgroup G).map d = ⊤ := Subgroup.map_top_of_surjective d hd
    rw [show (⊤ : OpenSubgroup G).toSubgroup = ⊤ from rfl, hmap]
    exact Subgroup.index_top
  have h := v.normalizedValue_spec ⊤ a
  simpa [hf, normalizedHom] using h

/-- Construct every indexed valuation from the single valuation in the book. -/
def toPValuation (hd : Function.Surjective d) : PValuation (A := A) P d where
  valuation := v.normalizedHom hd
  integers := by simpa using v.integers
  mod_integers := by simpa using v.mod_integers
  norm_image H := by
    simpa only [MonoidHom.coe_comp, Function.comp_def, normalizedHom_top] using v.norm_image H
  normalized H a := by
    simpa only [normalizedHom_top] using v.normalizedValue_spec H a

end BasePValuation
end
end LeanNTBench.ClassField

end NT0318Inline11

/- Inlined, preserving attribution, from Common/ClassField/UnramifiedExtension.lean. -/
section NT0318Inline12

/-! Statement objects for Neukirch IV.5 Exercise 1 (Dwork's theorem).
The units in the maximal unramified extension are the union of the units
in its finite subextensions (IV.4, p. 289). The norm between two maximal
unramified extensions is the actual finite coset product, even though their
absolute subgroups need not be open. No reciprocity identity is assumed.
-/

namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))

/-- The subgroup fixing the maximal unramified extension of the field H. -/
def unramifiedSubgroup (H : OpenSubgroup G) : Subgroup G :=
  H.toSubgroup ⊓ d.ker

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem unramifiedSubgroup_mono {L H : OpenSubgroup G} (h : L ≤ H) :
    unramifiedSubgroup d L ≤ unramifiedSubgroup d H :=
  inf_le_inf_right _ h

/-- Finiteness needed to define the relative norm; the two subgroups
themselves are usually not open. -/
theorem unramified_quotient_finite (L H : OpenSubgroup G) :
    Finite (unramifiedSubgroup d H ⧸
      (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H)) := by
  have heq : (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H) =
      L.toSubgroup.subgroupOf (unramifiedSubgroup d H) := by
    ext x
    change ((x : G) ∈ L ∧ d (x : G) = 1) ↔ (x : G) ∈ L
    exact and_iff_left x.property.2
  rw [heq]
  letI : L.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

/-- The actual norm from the maximal unramified extension of L to that of H. -/
def unramifiedNorm (L H : OpenSubgroup G) (h : L ≤ H) :
    fixedSubgroup G A (unramifiedSubgroup d L) →*
      fixedSubgroup G A (unramifiedSubgroup d H) :=
  letI := unramified_quotient_finite d L H
  relativeNorm G A (unramifiedSubgroup d H) (unramifiedSubgroup d L)
    (unramifiedSubgroup_mono d h)

/-- Membership in the union of finite unramified unit groups. Relative
valuations are constructed from the single Henselian base valuation.
This is the source's direct-limit definition, not a freely chosen valuation
on an infinite extension. -/
def IsUnramifiedUnit (v : BasePValuation (A := A) P d)
    (hd : Function.Surjective d) (H : OpenSubgroup G)
    (y : fixedSubgroup G A (unramifiedSubgroup d H)) : Prop :=
  ∃ (S : OpenSubgroup G), S ≤ H ∧ unramifiedSubgroup d H ≤ S.toSubgroup ∧
    ∃ u : Fixed (A := A) S,
      (u : A) = (y : A) ∧ v.normalizedHom hd S u = 1

end
end LeanNTBench.ClassField

end NT0318Inline12

/- Inlined, preserving attribution, from Common/ClassField/Microprime.lean. -/
section NT0318Inline13

/-! Microprimes and norm quotients in Neukirch IV.4 Exercise 1 and IV.5
Exercise 3 (pp. 290, 299). Only objects, maps and defining predicates are
introduced here; existence of the reciprocity mapping is an exercise target. -/
namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Positive integral degree relative to K. -/
def IsPositiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  s ∈ H ∧ residueDegree d H ≠ 0 ∧
    ∃ n : ℕ, 0 < n ∧ d s = Multiplicative.ofAdd
      ((n * residueDegree d H : ℕ) : ZP Set.univ)

/-- A Frobenius that is not a proper positive power of another Frobenius. -/
def IsPrimitiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  IsPositiveFrobenius d H s ∧
    ¬ ∃ t : G, IsPositiveFrobenius d H t ∧ ∃ n : ℕ, 1 < n ∧ s = t ^ n

def conjugacyClassIn (H : OpenSubgroup G) (s : G) : Set G :=
  (fun t => t * s * t⁻¹) '' (H : Set G)

/-- The spectrum consists of actual conjugacy classes of primitive Frobenii. -/
def Microprime (d : G →* Multiplicative (ZP Set.univ)) (H : OpenSubgroup G) :=
  {P : Set G // ∃ s, IsPrimitiveFrobenius d H s ∧ P = conjugacyClassIn H s}

def MicroprimeLiesOver {d : G →* Multiplicative (ZP Set.univ)}
    {L H : OpenSubgroup G} (P : Microprime d L) (Q : Microprime d H) : Prop :=
  ∃ s ∈ P.val, ∃ t ∈ Q.val, ∃ n : ℕ, 0 < n ∧ s = t ^ n

/-- The assumption on closed abelian subgroups in IV.4 Exercise 1,
where the spectrum and its restriction mapping are introduced. -/
def ClosedAbelianSubgroupsProcyclic (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) →
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
    ∃ s ∈ H, closure ((Subgroup.zpowers s : Subgroup G) : Set G) = (H : Set G)

/-- N_{kbar/K} A_{kbar}: the intersection of actual finite-extension norm images. -/
def absoluteNormSubgroup (H : OpenSubgroup G) : Subgroup (Fixed (A := A) H) :=
  ⨅ L : {L : OpenSubgroup G // L ≤ H}, (openNorm L.val H L.property).range

/-- The raw quotient. Its canonical map to the completion below need not be
surjective without an additional completeness theorem. -/
abbrev RawAbsoluteNormQuotient (H : OpenSubgroup G) :=
  Fixed (A := A) H ⧸ absoluteNormSubgroup (A := A) H

/-- A finite collection of extensions of `H`. -/
abbrev NormLevels (H : OpenSubgroup G) := {L : OpenSubgroup G // L ≤ H}

/-- Intersect the genuine norm images at a finite collection of levels. -/
def finiteNormSubgroup (H : OpenSubgroup G) (S : Finset (NormLevels H)) :
    Subgroup (Fixed (A := A) H) where
  carrier := {a | ∀ L ∈ S, a ∈ (openNorm L.val H L.property).range}
  one_mem' := by intro L _; exact Subgroup.one_mem _
  mul_mem' := by
    intro a b ha hb L hL
    exact Subgroup.mul_mem _ (ha L hL) (hb L hL)
  inv_mem' := by
    intro a ha L hL
    exact Subgroup.inv_mem _ (ha L hL)

abbrev FiniteNormQuotient (H : OpenSubgroup G) (S : Finset (NormLevels H)) :=
  Fixed (A := A) H ⧸ finiteNormSubgroup (A := A) H S

/-- Forget some finite norm congruences. -/
def finiteNormTransition (H : OpenSubgroup G)
    (T S : Finset (NormLevels H)) (hTS : T ⊆ S) :
    FiniteNormQuotient (A := A) H S →* FiniteNormQuotient (A := A) H T :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro a ha L hL
    exact ha L (hTS hL))

/-- The canonical inverse limit over finite collections of actual norm
images. Compatibility is data about coordinates, not an assumed theorem
identifying the limit with the raw quotient. -/
structure CompletedNormQuotient (H : OpenSubgroup G) where
  coord : ∀ S : Finset (NormLevels H), FiniteNormQuotient (A := A) H S
  compatible : ∀ (T S : Finset (NormLevels H)) (hTS : T ⊆ S),
    finiteNormTransition (A := A) H T S hTS (coord S) = coord T

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Compatible families are equal when every coordinate is equal. -/
theorem CompletedNormQuotient.ext {H : OpenSubgroup G}
    {x y : CompletedNormQuotient (A := A) H}
    (h : ∀ S, x.coord S = y.coord S) : x = y := by
  cases x with
  | mk cx hx =>
    cases y with
    | mk cy hy =>
      have hc : cx = cy := funext h
      subst cy
      rfl

/-- The inverse limit carries its pointwise commutative group law. -/
instance (H : OpenSubgroup G) : CommGroup (CompletedNormQuotient (A := A) H) where
  one := ⟨fun _ => 1, by intros; simp⟩
  mul x y := ⟨fun S => x.coord S * y.coord S, by
    intro T S hTS
    simp [map_mul, x.compatible T S hTS, y.compatible T S hTS]⟩
  inv x := ⟨fun S => (x.coord S)⁻¹, by
    intro T S hTS
    simp [map_inv, x.compatible T S hTS]⟩
  mul_assoc x y z := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_assoc _ _ _
  one_mul x := by
    apply CompletedNormQuotient.ext
    intro S
    exact one_mul _
  mul_one x := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_one _
  inv_mul_cancel x := by
    apply CompletedNormQuotient.ext
    intro S
    exact inv_mul_cancel _
  mul_comm x y := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_comm _ _

/-- An actual fixed element defines compatible finite norm classes. -/
def absoluteNormCompletionOfFixed (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    CompletedNormQuotient (A := A) H where
  coord _ := QuotientGroup.mk a
  compatible T S hTS := by
    simp [finiteNormTransition]

/-- The canonical comparison from the raw quotient to its finite-norm
completion. No surjectivity claim is built into this map. -/
def rawToNormCompletion (H : OpenSubgroup G) :
    RawAbsoluteNormQuotient (A := A) H → CompletedNormQuotient (A := A) H :=
  fun x => Quotient.liftOn' x (fun a => absoluteNormCompletionOfFixed H a) (by
      intro a b hab
      have hcoord : ∀ S : Finset (NormLevels H),
          (absoluteNormCompletionOfFixed H a).coord S =
            (absoluteNormCompletionOfFixed H b).coord S := by
        intro S
        change (QuotientGroup.mk a : FiniteNormQuotient (A := A) H S) =
          QuotientGroup.mk b
        exact QuotientGroup.eq.mpr (by
        change a⁻¹ * b ∈ finiteNormSubgroup H S
        intro L hL
        have hmem : a⁻¹ * b ∈ absoluteNormSubgroup (A := A) H :=
          QuotientGroup.leftRel_apply.mp hab
        exact (show absoluteNormSubgroup (A := A) H ≤
          (openNorm L.val H L.property).range from
            iInf_le (fun L : NormLevels H => (openNorm L.val H L.property).range) L) hmem)
      exact CompletedNormQuotient.ext hcoord
    )

/-- Formula (5.2) at every finite Galois level. The fixed field Σ is taken
inside L-tilde, hence its subgroup contains L ∩ ker d. This is a predicate
on a proposed map, not an assumption that a reciprocity map exists. -/
def IsMicroprimeReciprocity (d : G →* Multiplicative (ZP Set.univ))
    (v : BasePValuation (A := A) Set.univ d) (hd : Function.Surjective d)
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H : OpenSubgroup G) (P : Microprime d H) (s : G),
    IsPrimitiveFrobenius d H s → P.val = conjugacyClassIn H s →
    ∀ (L : OpenSubgroup G) (hLH : L ≤ H),
      (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
      ∀ (S : OpenSubgroup G) (hSH : S ≤ H),
        closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d L : Subgroup G) : Set G) =
          (S : Set G) →
        ∀ π : Fixed (A := A) S,
          v.normalizedHom hd S π = Multiplicative.ofAdd (1 : ZP Set.univ) →
          (r H P).coord {⟨L, hLH⟩} = QuotientGroup.mk (openNorm S H hSH π)

/-- Norm compatibility with the residue-degree weight witnessed by
`s = t ^ n`. At each finite collection of base levels, a sufficiently
precise upstairs coordinate controls the norm of every representative. -/
def MicroprimeNormCompatible (d : G →* Multiplicative (ZP Set.univ))
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (P : Microprime d L) (Q : Microprime d H)
    (s : G), s ∈ P.val →
    ∀ (t : G), t ∈ Q.val →
    ∀ (n : ℕ), 0 < n → s = t ^ n →
    ∀ S : Finset (NormLevels H), ∃ T : Finset (NormLevels L),
      ∀ a : Fixed (A := A) L,
        (QuotientGroup.mk a : FiniteNormQuotient (A := A) L T) = (r L P).coord T →
        (QuotientGroup.mk (openNorm L H hLH a) : FiniteNormQuotient (A := A) H S) =
          ((r H Q).coord S) ^ n

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- At each finite cyclic open level, the norm quotient has the degree of the
extension, and every element of norm one is a cyclic coboundary. -/
def RawCyclicClassFieldAxiom : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (_hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal) (s : H),
    (∀ q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup,
      q ∈ Subgroup.zpowers (QuotientGroup.mk s)) →
    let N := (openNorm (A := A) L H hLH).range
    Finite (Fixed (A := A) H ⧸ N) ∧
      Nat.card (Fixed (A := A) H ⧸ N) =
        Nat.card (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ∧
      ∀ a : Fixed (A := A) L,
        openNorm (A := A) L H hLH a = 1 ↔
          ∃ b : Fixed (A := A) L, (a : A) = (s : G) • (b : A) * (b : A)⁻¹


end LeanNTBench.ClassField

end NT0318Inline13

/- Inlined, preserving attribution, from Common/LocalClassField/TopologicalGeneration.lean. -/
section NT0318Inline14
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# normalized degree and Frobenius theory: topological generation

This file contains the small amount of topological-generation theory used in
the construction of Frobenius fixed fields, next to its sole application.
-/

open Set
open scoped Topology Pointwise

universe u v

section

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A set topologically generates a group when the closure of the abstract
subgroup it generates is the whole group. -/
def TopologicallyGenerates (X : Set G) : Prop :=
  (Subgroup.closure X).topologicalClosure = ⊤

/-- Topological generation is equivalently density of the generated abstract
subgroup. -/
theorem topologicallyGenerates_iff_dense {X : Set G} :
    TopologicallyGenerates (G := G) X ↔
      Dense ((Subgroup.closure X : Subgroup G) : Set G) := by
  rw [TopologicallyGenerates, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]

/-- The closed subgroup topologically generated by a set. -/
def closedSubgroupGenerated (X : Set G) : ClosedSubgroup G where
  toSubgroup := (Subgroup.closure X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

/-- The canonical family in the closed subgroup that it generates. -/
def closedSubgroupGeneratedMap {A : Type v} (φ : A → G) :
    A → (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G) :=
  fun a =>
    ⟨φ a, Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨a, rfl⟩)⟩

/-- The canonical family topologically generates its closed generated
subgroup. -/
theorem closedSubgroupGeneratedMap_topologicallyGenerates {A : Type v}
    (φ : A → G) :
    TopologicallyGenerates
      (G := (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G))
      (Set.range (closedSubgroupGeneratedMap (G := G) φ)) := by
  let K : ClosedSubgroup G := closedSubgroupGenerated (G := G) (Set.range φ)
  let φK : A → (K : Subgroup G) := closedSubgroupGeneratedMap (G := G) φ
  let L : Subgroup (K : Subgroup G) := Subgroup.closure (Set.range φK)
  have hmap :
      Subgroup.map (K : Subgroup G).subtype L =
        Subgroup.closure (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · rw [Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      change φ a ∈ Subgroup.map (K : Subgroup G).subtype L
      exact ⟨φK a, Subgroup.subset_closure ⟨a, rfl⟩, rfl⟩
  have himage :
      ((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))) =
        ((Subgroup.map (K : Subgroup G).subtype L : Subgroup G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
  rw [topologicallyGenerates_iff_dense, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp only [mem_univ]
  · intro _
    change y ∈ closure ((L : Subgroup K) : Set K)
    rw [closure_subtype]
    change (y : G) ∈
      closure
        (((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))))
    rw [himage, hmap]
    change (y : G) ∈
      ((Subgroup.closure (Set.range φ)).topologicalClosure : Set G)
    exact y.2

/-- Membership in a closed generated subgroup is preserved by a continuous
homomorphism after mapping the generating set. -/
theorem map_mem_closedSubgroupGenerated_image
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (hy : y ∈ (closedSubgroupGenerated (G := G) X : Subgroup G)) :
    φ y ∈ (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H) := by
  let K : Subgroup G :=
    (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H).comap
      (φ : G →* H)
  have hX : X ⊆ K := by
    intro x hx
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨x, hx, rfl⟩)
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {x : G | φ x ∈
      (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H)}
    exact (closedSubgroupGenerated (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le (K := K)).2 hX) hKclosed) hy

/-- The singleton form of functoriality of closed topological generation. -/
theorem map_mem_closedSubgroupGenerated_singleton
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (hy : y ∈
      (closedSubgroupGenerated (G := G) ({x} : Set G) : Subgroup G)) :
    φ y ∈
      (closedSubgroupGenerated (G := H) ({φ x} : Set H) : Subgroup H) := by
  simpa using
    (map_mem_closedSubgroupGenerated_image (G := G) (H := H) φ
      (X := ({x} : Set G)) hy)

/-- A dense image of the infinite cyclic group is topologically generated by
the image of `1`. -/
theorem topologicallyGenerates_singleton_of_denseRange_mint
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : Multiplicative ℤ →* H) (hf : DenseRange f) :
    TopologicallyGenerates
      (G := H) ({f (Multiplicative.ofAdd 1)} : Set H) := by
  let g : H := f (Multiplicative.ofAdd 1)
  have hsubset :
      Set.range f ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hz : f n ∈ Subgroup.zpowers g := by
      have hEq : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [hEq]
      exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact Subgroup.le_topologicalClosure _
      (by simpa [g, Subgroup.zpowers_eq_closure] using hz)
  have hclosure :
      closure (Set.range f) ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) :=
    closure_minimal hsubset (Subgroup.isClosed_topologicalClosure _)
  rw [TopologicallyGenerates]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Set.range f) := by
    rw [hf.closure_range]
    simp only [mem_univ]
  exact hclosure hx'

/-- Topological generation pushes forward along a continuous surjective
homomorphism. -/
theorem topologicallyGenerates_image_of_continuousSurjective
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (hfsurj : Function.Surjective f)
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates (G := H) (f '' X) := by
  have hmap :
      (Subgroup.closure X).map f = Subgroup.closure (f '' X) := by
    simpa using MonoidHom.map_closure f X
  have htop :
      ((Subgroup.closure X).map f).topologicalClosure = ⊤ := by
    exact DenseRange.topologicalClosure_map_subgroup
      (f := f) (hf := hf) (hf' := hfsurj.denseRange)
      (by simpa [TopologicallyGenerates] using hX)
  rw [TopologicallyGenerates, ← hmap]
  exact htop

/-- Topological generation descends to a quotient by a normal subgroup. -/
theorem topologicallyGenerates_quotient_image
    (N : Subgroup G) [N.Normal]
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates
      (G := G ⧸ N) ((QuotientGroup.mk' N) '' X) :=
  topologicallyGenerates_image_of_continuousSurjective
    (G := G) (H := G ⧸ N) (QuotientGroup.mk' N)
    continuous_quotient_mk' (QuotientGroup.mk'_surjective N) hX

end

end ClassFormation

end NT0318Inline14

/- Inlined, preserving attribution, from Common/LocalClassField/ProfiniteIntegerCore.lean. -/
section NT0318Inline15
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

namespace ClassFormation

/-!
# Profinite completion of the integers

We construct `ℤ̂` as the topological closure of the diagonal image of `ℤ`
inside the product of all positive cyclic quotients `ZMod n`.  This realizes
the canonical reduction maps and the dense integer embedding directly in
Mathlib.
-/

open scoped Topology

private structure ZHatIndex where
  modulus : ℕ
  positive : 0 < modulus

private instance (i : ZHatIndex) : NeZero i.modulus :=
  ⟨Nat.ne_of_gt i.positive⟩

private def zHatIndex (n : ℕ) (hn : 0 < n) : ZHatIndex :=
  ⟨n, hn⟩

private abbrev ZHatAmbient : Type 0 :=
  ∀ i : ZHatIndex, ZMod i.modulus

private def zHatDiagonal : ℤ →+* ZHatAmbient where
  toFun a i := (a : ZMod i.modulus)
  map_zero' := by
    funext i
    exact Int.cast_zero
  map_one' := by
    funext i
    exact Int.cast_one
  map_add' a b := by
    funext i
    exact Int.cast_add a b
  map_mul' a b := by
    funext i
    exact Int.cast_mul a b

private def zHatIntegerSubring : Subring ZHatAmbient :=
  zHatDiagonal.range

private abbrev ZHatClosureModel : Type 0 :=
  zHatIntegerSubring.topologicalClosure

/-- The profinite completion `ℤ̂ = lim ℤ/nℤ` over all positive moduli.

This is deliberately a `def`, rather than an `abbrev`: clients use the
reduction maps and the representation equivalence below instead of depending
on the closure subtype. -/
def ZHat : Type 0 :=
  ZHatClosureModel

/-- The closure model equips `ZHat` with its canonical commutative ring structure. -/
instance : CommRing ZHat := by
  change CommRing ZHatClosureModel
  infer_instance

/-- The closure model equips `ZHat` with its subspace topology. -/
instance : TopologicalSpace ZHat := by
  change TopologicalSpace ZHatClosureModel
  infer_instance

/-- Ring operations on `ZHat` are continuous for the closure-model topology. -/
instance : IsTopologicalRing ZHat := by
  change IsTopologicalRing ZHatClosureModel
  infer_instance

/-- The closure-model topology on `ZHat` is Hausdorff. -/
instance : T2Space ZHat := by
  change T2Space ZHatClosureModel
  infer_instance

/-- The profinite integer model is totally disconnected. -/
instance : TotallyDisconnectedSpace ZHat := by
  change TotallyDisconnectedSpace ZHatClosureModel
  infer_instance

/-- The profinite integer closure model is compact. -/
instance : CompactSpace ZHat :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure zHatIntegerSubring).isClosedEmbedding_subtypeVal

/-- `ZHat` as Mathlib's bundled profinite additive group. -/
def zHatProfiniteAddGrp : ProfiniteAddGrp :=
  ProfiniteAddGrp.of ZHat

/-- The multiplicative presentation of `ZHat` remains totally disconnected. -/
instance : TotallyDisconnectedSpace (Multiplicative ZHat) := by
  change TotallyDisconnectedSpace ZHat
  infer_instance

/-- The multiplicative presentation of `ZHat` as Mathlib's bundled profinite
group.  Its multiplication is addition in `ZHat`. -/
def zHatMulProfiniteGrp : ProfiniteGrp :=
  ProfiniteGrp.of (Multiplicative ZHat)

/-- The canonical continuous reduction `ℤ̂ → ℤ/nℤ`. -/
def zHatReduction (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ZHat (ZMod n) where
  toFun x := (show ZHatClosureModel from x).1 (zHatIndex n hn)
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous
      (fun x : ZHatClosureModel => x.1 (zHatIndex n hn))
    exact (continuous_apply (zHatIndex n hn)).comp continuous_subtype_val

/-- Reduction agrees with the ordinary integer cast.  This is the public
computation rule; it does not expose the closure model used to construct
`ZHat`. -/
@[simp] theorem zHatReduction_intCast (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn (a : ZHat) = (a : ZMod n) :=
  rfl

/-- Reduction modulo one sends every profinite integer to the unique residue class. -/
@[simp] theorem zHatReduction_one (n : ℕ) (hn : 0 < n) :
    zHatReduction n hn (1 : ZHat) = 1 := by
  simpa only [Int.cast_one] using zHatReduction_intCast n hn 1

namespace ZHat

/-- Profinite integers are determined by all positive-modulus reductions. -/
@[ext]
theorem ext {x y : ZHat}
    (h : ∀ n (hn : 0 < n), zHatReduction n hn x = zHatReduction n hn y) :
    x = y := by
  apply Subtype.ext
  funext i
  rcases i with ⟨n, hn⟩
  exact h n hn

end ZHat

/-- Reduction maps commute with reduction along a divisibility relation. -/
theorem zHatReduction_transition {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) (x : ZHat) :
    ZMod.castHom hmn (ZMod m) (zHatReduction n hn x) =
      zHatReduction m hm x := by
  let f : ZHatAmbient → ZMod m :=
    fun z => ZMod.castHom hmn (ZMod m) (z (zHatIndex n hn))
  let g : ZHatAmbient → ZMod m :=
    fun z => z (zHatIndex m hm)
  have hfg : Set.EqOn f g (zHatIntegerSubring : Set ZHatAmbient) := by
    rintro _ ⟨a, rfl⟩
    exact map_intCast (ZMod.castHom hmn (ZMod m)) a
  have hf : Continuous f :=
    continuous_of_discreteTopology.comp (continuous_apply (zHatIndex n hn))
  have hg : Continuous g :=
    continuous_apply (zHatIndex m hm)
  exact hfg.closure hf hg x.property

/-- The ordinary integers have dense image in their profinite completion. -/
theorem denseRange_intCast_zHat :
    DenseRange (Int.castRingHom ZHat) := by
  have hinclusion : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring)) := by
    apply (denseRange_inclusion_iff
      (Subring.le_topologicalClosure zHatIntegerSubring)).2
    change closure (zHatIntegerSubring : Set ZHatAmbient) ⊆
      closure (zHatIntegerSubring : Set ZHatAmbient)
    exact Set.Subset.rfl
  have hdiagonal : DenseRange zHatDiagonal.rangeRestrict :=
    zHatDiagonal.rangeRestrict_surjective.denseRange
  have hcomp : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
        zHatDiagonal.rangeRestrict) :=
    hinclusion.comp hdiagonal
      (continuous_inclusion
        (Subring.le_topologicalClosure zHatIntegerSubring))
  have heq :
      Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
          zHatDiagonal.rangeRestrict =
        (fun a : ℤ => Int.castRingHom ZHat a) := by
    funext a
    apply Subtype.ext
    funext i
    rfl
  rw [heq] at hcomp
  exact hcomp

/-- The element `1` topologically generates the additive profinite integers,
written multiplicatively. -/
theorem zHatOne_topologicallyGenerates :
    TopologicallyGenerates
      (G := Multiplicative ZHat)
      ({Multiplicative.ofAdd (1 : ZHat)} : Set (Multiplicative ZHat)) := by
  let f : Multiplicative ℤ →* Multiplicative ZHat :=
    AddMonoidHom.toMultiplicative (Int.castRingHom ZHat).toAddMonoidHom
  have hf : DenseRange f := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) from
        fun x => ⟨Multiplicative.toAdd x, rfl⟩).denseRange
    have hCast :
        DenseRange
          (Multiplicative.ofAdd ∘ fun a : ℤ => (a : ZHat)) :=
      hOfAdd.comp denseRange_intCast_zHat continuous_id
    have hToAdd :
        DenseRange (Multiplicative.toAdd : Multiplicative ℤ → ℤ) :=
      (show Function.Surjective
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) from
        fun a => ⟨Multiplicative.ofAdd a, rfl⟩).denseRange
    simpa [f, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  simpa [f] using
    (topologicallyGenerates_singleton_of_denseRange_mint f hf)

end ClassFormation

end NT0318Inline15

/- Inlined, preserving attribution, from Common/ClassField/FrobeniusCharacter.lean. -/
section NT0318Inline16

/-! The character of an unramified finite G-set cover induced by d.
This specifies the actual character; existence and bijectivity remain targets. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B.IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A character on the deck group is induced by the normalized degree.
For σ in the base-point stabilizer, its degree modulo d(G_x) is the
base absolute residue degree times the character's residue class.
The natural representative of a ZMod class merely makes this formula
explicit; changing it by a multiple of f gives the same quotient class. -/
def IsInducedDegreeCharacter (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (χ : ↥(deck G f) →* Multiplicative (ZMod (inertiaDeg G d f x))) : Prop :=
  ∀ (ε : ↥(deck G f)) (σ : G), σ ∈ MulAction.stabilizer G (f.1 x) →
    ε.val x = σ • x →
    (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ dImg G d x) =
      QuotientAddGroup.mk (absoluteDegree G d (f.1 x) •
        ((Multiplicative.toAdd (χ ε)).val : ZHatModel))

end DegreeModulation
end LeanNTBench.ClassField

end NT0318Inline16

/- Inlined, preserving attribution, from solutions/Neukirch_ANT_IV_6_Ex16.lean. -/
section NT0318Inline17
/- @problem
id:          NT-0315
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex16
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex16.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/325
upstream:
reviewed_by:
defects:
-/


/- Proof-only profinite subgroup classification adapted from Naganori Yamaguchi,
Common/LocalClassField/ProfiniteInteger.lean, Apache-2.0. Inlined here. -/
set_option autoImplicit false

namespace NT0315Profinite
open ClassFormation

/-!
# normalized degree and Frobenius theory: the profinite integers

This file supplies the source-producing facts about `ℤ̂` used to normalize the
surjection in the opening datum of abstract valuation theory.  In particular,
multiplication by a positive integer identifies `ℤ̂` with the closed subgroup
`n ℤ̂`, which is the kernel of reduction modulo `n`.
-/

noncomputable section

/-- Distinct natural powers of the canonical positive generator of `ℤ̂` are
distinct.  This common exponent-uniqueness fact is independent of the later
reciprocity constructions that use it. -/
theorem proCIntegerOne_pow_nat_injective :
    Function.Injective (fun n : ℕ =>
      (Multiplicative.ofAdd (1 : ZHat)) ^ n) := by
  intro a b hab
  let m := a + b + 1
  have hm : 0 < m := by simp [m]
  have ha : a < m := by omega
  have hb : b < m := by omega
  have habAdd := congrArg Multiplicative.toAdd hab
  have habAdd' : a • (1 : ZHat) = b • (1 : ZHat) := by
    simpa using habAdd
  have habRed := congrArg (fun z : ZHat => zHatReduction m hm z) habAdd'
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  change zHatReduction m hm (a • (1 : ZHat)) =
      zHatReduction m hm (b • (1 : ZHat)) at habRed
  rw [map_nsmul, map_nsmul, hredOne] at habRed
  have hval := congrArg ZMod.val habRed
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

/-- Multiplication by `n` on the additive group of the profinite integers. -/
def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

/-- The defining evaluation formula for `zHatMulNat` is `zHatMulNat n x = n • x`. -/
@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl

private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv

/-- Multiplication by a positive integer is injective on `ℤ̂`. -/
theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj

/-- The image `n ℤ̂` is closed. -/
theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed

/-- Establishes the identity `zHatReduction n hn ((Int.castRingHom ZHat) a) = (a : ZMod n)`. -/
@[simp]
theorem zHatReduction_int (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn
        ((Int.castRingHom ZHat) a) =
      (a : ZMod n) :=
  rfl

/-- Reduction modulo a positive integer is onto. -/
theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

/--
Establishes the identity `zHatMulNat n ((Int.castRingHom ZHat) a) = (Int.castRingHom ZHat) ((n :
ℤ) * a)`.
-/
@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]

/-- The subgroup `n ℤ̂` is exactly the kernel of reduction modulo `n`. -/
theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure

/-- The additive index of `n ℤ̂` in `ℤ̂` is `n`. -/
theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

/-- Every additive subgroup of finite nonzero index in `ℤ̂` is the expected
principal subgroup.  Closedness is not needed: the quotient is abelian, so its
cardinality annihilates every quotient class, and comparison of indices forces
equality. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

/-- Index-explicit form of the classification of finite-index additive
subgroups of `ℤ̂`. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)

/-- A subgroup with finite quotient is the subgroup obtained by multiplying by
its index. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_finite_quotient
    (H : AddSubgroup ZHat) [Finite (ZHat ⧸ H)] :
    H = (zHatMulNat H.index).toAddMonoidHom.range :=
  zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    H.index_ne_zero_of_finite

/-- Multiplication by `n > 0` identifies `ℤ̂` continuously with its image. -/
noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- Division by `n` on the subgroup `n ℤ̂`. -/
noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm

/-- Establishes the identity `zHatMulNat n (zHatDivide n hn y) = y.1`. -/
@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)

/-- Establishes the identity `zHatDivide n hn ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x`. -/
@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x

end
end NT0315Profinite


namespace LeanNTBench.ClassField
noncomputable section

/-- Multiplication by a nonzero natural number has open range in the product
of all p-adic integer rings. -/
theorem zp_nsmul_range_isOpen (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP Set.univ => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP Set.univ => n • z) := by
    intro x hx
    let z : ZP Set.univ := fun p =>
      if hp : (p.1 : ℕ) ∣ n then
        Classical.choose (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      else
        Classical.choose (isUnit_iff_exists_inv.mp (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp)))) * x p
    refine ⟨z, funext fun p => ?_⟩
    by_cases hp : (p.1 : ℕ) ∣ n
    · have hz := Classical.choose_spec
        (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      simpa [z, hp, nsmul_eq_mul, mul_comm] using hz.symm
    · have hu : IsUnit (n : ℤ_[p.1.1]) := by
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp))
      change (n : ℤ_[p.1.1]) * z p = x p
      rw [show z p = Classical.choose (isUnit_iff_exists_inv.mp hu) * x p by simp [z, hp]]
      rw [← mul_assoc, (Classical.choose_spec (isUnit_iff_exists_inv.mp hu)), one_mul]
  have hzero : (0 : ZP Set.univ) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP Set.univ) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

end
end LeanNTBench.ClassField



namespace LeanNTBench.ClassField
noncomputable section

theorem zp_finite_approximation (s : Finset {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (k : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, ℕ)
    (x : ZP Set.univ) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ p.1.2.ne_zero
  have hcop : (s : Set _).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes p.1.2 q.1.2).mpr (fun heq =>
      hpq (Subtype.ext (Subtype.ext heq)))
  let a := Nat.chineseRemainderOfFinset b m s hm hcop
  refine ⟨a.1, ?_⟩
  intro p hp
  have hmod := a.2 p hp
  simp only [m, b] at hmod
  have hcast : (a.1 : ZMod (p.1.1 ^ k p)) = ((x p).appr (k p) : ZMod (p.1.1 ^ k p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [PadicInt.toZModPow, PadicInt.toZModHom] using hcast

private theorem padic_congruence_mem_open
    (p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (x : ℤ_[p.1.1]) (U : Set ℤ_[p.1.1])
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k x → y ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
  refine ⟨k, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]


/-- The ordinary nonnegative integers are dense in the product of all p-adic
integer rings. The simultaneous approximation is the finite Chinese remainder
theorem, with no imposed compatibility between different primes. -/
theorem zp_nat_diagonal_dense :
    DenseRange (fun n : ℕ => (n : ZP Set.univ)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation s k x
  refine ⟨(a : ZP Set.univ), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

theorem zp_diagonal_multiples_closure (n : ℕ) :
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
      Set.range (fun z : ZP Set.univ => n • z) := by
  let f : ZP Set.univ → ZP Set.univ := fun z => n • z
  have hf : Continuous f := continuous_nsmul n
  have hclosed : IsClosedMap f := hf.isClosedMap
  calc
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
        closure (f '' Set.range (fun k : ℕ => (k : ZP Set.univ))) := by
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨(k : ZP Set.univ), ⟨k, rfl⟩, by simp [f, nsmul_eq_mul]⟩
          · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, by simp [f, nsmul_eq_mul]⟩
    _ = f '' closure (Set.range (fun k : ℕ => (k : ZP Set.univ))) :=
      hclosed.closure_image_eq_of_continuous hf _
    _ = Set.range f := by rw [zp_nat_diagonal_dense.closure_range]; simp

theorem zp_degree_isOpenMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IsOpenMap d :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (IsQuotientMap.of_surjective_continuous hd_surj hd_cont)).isOpenMap

private theorem zpowers_kernel_closure_contains_degree_preimage
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (hs : s ∈ M) :
    (M : Set G) ∩ d ⁻¹' closure (Set.range (fun k : ℤ => d (s ^ k))) ⊆
      closure ((Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
  intro g hg
  have hgc : g ∈ closure (d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    (zp_degree_isOpenMap d hd_cont hd_surj).preimage_closure_subset_closure_preimage hg.2
  have hgi : g ∈ closure ((M : Set G) ∩ d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    by simpa only [Set.inter_comm] using M.isOpen.closure_inter ⟨hgc, hg.1⟩
  apply (closure_mono ?_) hgi
  rintro x ⟨hxM, k, hk⟩
  have hspow : s ^ k ∈ M.toSubgroup := M.toSubgroup.zpow_mem hs k
  have hker : x * (s ^ k)⁻¹ ∈ d.ker := by
    change d (x * (s ^ k)⁻¹) = 1
    rw [map_mul, map_inv, ← hk, mul_inv_cancel]
  have hMker : x * (s ^ k)⁻¹ ∈ M.toSubgroup ⊓ d.ker :=
    ⟨M.toSubgroup.mul_mem hxM (M.toSubgroup.inv_mem hspow), hker⟩
  have hsup : (x * (s ^ k)⁻¹) * s ^ k ∈
      Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) :=
    (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).mul_mem
      ((le_sup_right : M.toSubgroup ⊓ d.ker ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)) hMker)
      ((le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker))
        (Subgroup.zpow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) k))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hsup

theorem zpowers_unramified_closure_isOpen
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ M)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP Set.univ)) :
    IsOpen (closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d M : Subgroup G) : Set G)) := by
  let K : Subgroup G :=
    (Subgroup.zpowers s ⊔ unramifiedSubgroup d M).topologicalClosure
  let t : G := s ^ q
  have hdt : d t = Multiplicative.ofAdd (q * n : ZP Set.univ) := by
    dsimp [t]
    rw [map_pow, hds]
    change Multiplicative.ofAdd (q • (n : ZP Set.univ)) =
      Multiplicative.ofAdd (q * n : ZP Set.univ)
    simp [nsmul_eq_mul]
  have hqn : q * n ≠ 0 := mul_ne_zero hq hn
  have hrange : Set.range
      (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z)) ⊆
      closure (Set.range (fun k : ℤ => d (t ^ k))) := by
    have hsmall : Set.range
        (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)) ⊆
        Set.range (fun k : ℤ => d (t ^ k)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      change d (t ^ (k : ℤ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      rw [zpow_natCast, map_pow, hdt]
      change Multiplicative.ofAdd (k • (q * n : ZP Set.univ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      simp [nsmul_eq_mul, mul_comm]
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : Multiplicative.ofAdd ((q * n) • z) ∈
        closure (Set.range
          (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ))) := by
      change (q * n) • z ∈ closure
        (Set.range (fun k : ℕ => ((q * n) * k : ZP Set.univ)))
      convert (show (q * n) • z ∈
        Set.range (fun w : ZP Set.univ => (q * n) • w) from ⟨z, rfl⟩) using 1
      simpa only [Nat.cast_mul, mul_assoc] using
        zp_diagonal_multiples_closure (q * n)
    exact closure_mono hsmall hz
  have hpre0 : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆
      closure ((Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
    intro g hg
    exact zpowers_kernel_closure_contains_degree_preimage d hd_cont hd_surj M t
      (by simpa [t] using hsq) ⟨hg.1, hrange hg.2⟩
  have hauxle : Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) ≤
      Subgroup.zpowers s ⊔ unramifiedSubgroup d M := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      exact (le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ unramifiedSubgroup d M)
        (Subgroup.pow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) q)
    · exact le_sup_right
  have hpre : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆ (K : Set G) := by
    exact hpre0.trans (closure_mono hauxle)
  have hopenpre : IsOpen ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    have hopen : IsOpen (Set.range
        (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) :=
      zp_nsmul_range_isOpen (q * n) hqn
    exact M.isOpen.inter (hopen.preimage hd_cont)
  have hone : (1 : G) ∈ ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    refine ⟨M.one_mem, ⟨0, ?_⟩⟩
    simp
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_of_mem_nhds K
      (Filter.mem_of_superset (hopenpre.mem_nhds hone) hpre)
  simpa [K, Subgroup.topologicalClosure_coe] using hKopen

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField
noncomputable section

open scoped Topology

private def zHatReductionRing (n : ℕ) (hn : 0 < n) :
    ClassFormation.ZHat →+* ZMod n where
  toFun := ClassFormation.zHatReduction n hn
  map_zero' := by rfl
  map_one' := ClassFormation.zHatReduction_one n hn
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

private def zHatToPadic (p : Nat.Primes) :
    ClassFormation.ZHat →+* ℤ_[p.1] := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  let f : (k : ℕ) → ClassFormation.ZHat →+* ZMod (p.1 ^ k) :=
    fun k => zHatReductionRing (p.1 ^ k) (pow_pos p.2.pos k)
  have hcompat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow p.1 hk) (ZMod (p.1 ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    ext x
    exact ClassFormation.zHatReduction_transition
      (pow_pos p.2.pos k1) (pow_pos p.2.pos k2) (pow_dvd_pow p.1 hk) x
  exact PadicInt.lift hcompat

private theorem zHatToPadic_spec (p : Nat.Primes) (k : ℕ) (x : ClassFormation.ZHat) :
    PadicInt.toZModPow k (zHatToPadic p x) =
      ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  unfold zHatToPadic
  simp only
  rw [← RingHom.comp_apply, PadicInt.lift_spec]
  rfl

private theorem zHatToPadic_intCast (p : Nat.Primes) (a : ℤ) :
    zHatToPadic p (a : ClassFormation.ZHat) = (a : ℤ_[p.1]) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [zHatToPadic_spec, ClassFormation.zHatReduction_intCast]
  exact (map_intCast (PadicInt.toZModPow (p := p.1) k) a).symm

private def zHatToZP : ClassFormation.ZHat →+* ZP Set.univ :=
  Pi.ringHom (fun p => zHatToPadic p.1)

@[simp] private theorem zHatToZP_intCast (a : ℤ) :
    zHatToZP (a : ClassFormation.ZHat) = (a : ZP Set.univ) := by
  funext p
  exact zHatToPadic_intCast p.1 a

private theorem zHatToPadic_continuous (p : Nat.Primes) :
    Continuous (zHatToPadic p) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply continuous_of_continuousAt_zero (zHatToPadic p).toAddMonoidHom
  rw [ContinuousAt]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1 hε
  let U : Set ClassFormation.ZHat :=
    {x | ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x = 0}
  have hU : U ∈ 𝓝 (0 : ClassFormation.ZHat) := by
    exact ((isOpen_discrete ({0} : Set (ZMod (p.1 ^ k)))).preimage
      (ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k)).continuous).mem_nhds
      (by simp)
  filter_upwards [hU] with x hx
  have hz : PadicInt.toZModPow k (zHatToPadic p x) = 0 := by
    rw [zHatToPadic_spec]
    exact hx
  have hn : ‖zHatToPadic p x‖ ≤ (p.1 : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker]
    exact hz
  simpa [dist_eq_norm] using lt_of_le_of_lt hn hk

private theorem zHatToZP_continuous : Continuous zHatToZP := by
  apply continuous_pi
  intro p
  exact zHatToPadic_continuous p.1

private theorem zHatToZP_surjective : Function.Surjective zHatToZP := by
  have hclosed : IsClosed (Set.range zHatToZP) :=
    by simpa only [Set.image_univ] using
      zHatToZP_continuous.isClosedMap _ isClosed_univ
  have hincl : Set.range (fun n : ℕ => (n : ZP Set.univ)) ⊆
      Set.range zHatToZP := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ClassFormation.ZHat), by simp⟩
  have hall : Set.range zHatToZP = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    calc
      Set.univ = closure (Set.range (fun n : ℕ => (n : ZP Set.univ))) :=
        zp_nat_diagonal_dense.closure_range.symm
      _ ⊆ closure (Set.range zHatToZP) := closure_mono hincl
      _ = Set.range zHatToZP := hclosed.closure_eq
  exact Set.range_eq_univ.mp hall

private theorem zHatReduction_crt (n : ℕ) (hn : 0 < n)
    (p : n.primeFactors) (x : ClassFormation.ZHat) :
    ZMod.equivPi n (Nat.ne_of_gt hn) (ClassFormation.zHatReduction n hn x) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x := by
  let f : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn x) p
  let g : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x
  have hf : Continuous f := by
    have h : Continuous (fun z : ZMod n => ZMod.equivPi n (Nat.ne_of_gt hn) z p) :=
      continuous_of_discreteTopology
    exact h.comp (ClassFormation.zHatReduction n hn).continuous
  have hg : Continuous g :=
    (ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)).continuous
  have hcast : Set.EqOn f g (Set.range (Int.castRingHom ClassFormation.ZHat)) := by
    rintro _ ⟨a, rfl⟩
    change ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn (a : ClassFormation.ZHat)) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) (a : ClassFormation.ZHat)
    rw [ClassFormation.zHatReduction_intCast,
      ClassFormation.zHatReduction_intCast]
    exact congrFun (map_intCast (ZMod.equivPi n (Nat.ne_of_gt hn)).toRingHom a) p
  have h := hcast.closure hf hg
    (show x ∈ closure (Set.range (Int.castRingHom ClassFormation.ZHat)) by
      rw [ClassFormation.denseRange_intCast_zHat.closure_range]
      trivial)
  exact h

private theorem zHatToZP_injective : Function.Injective zHatToZP := by
  intro x y hxy
  apply ClassFormation.ZHat.ext
  intro n hn
  apply (ZMod.equivPi n (Nat.ne_of_gt hn)).injective
  funext p
  let pp : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
  have hcoord : zHatToPadic pp x = zHatToPadic pp y :=
    congrFun hxy ⟨pp, Set.mem_univ pp⟩
  have hmod := congrArg (PadicInt.toZModPow (n.factorization p.1)) hcoord
  rw [zHatToPadic_spec, zHatToPadic_spec] at hmod
  rw [zHatReduction_crt n hn p x, zHatReduction_crt n hn p y]
  exact hmod

/-- The actual equivalence between the all-moduli closure and the product of
p-adic integer rings. -/
def zpZHatEquiv : ZP Set.univ ≃ₜ+ ClassFormation.ZHat := by
  let e : ClassFormation.ZHat ≃ ZP Set.univ :=
    Equiv.ofBijective zHatToZP ⟨zHatToZP_injective, zHatToZP_surjective⟩
  let eadd : ClassFormation.ZHat ≃+ ZP Set.univ :=
    { e with map_add' := fun x y => map_add zHatToZP x y }
  have hecont : Continuous (e : ClassFormation.ZHat → ZP Set.univ) :=
    zHatToZP_continuous
  have heinv : Continuous eadd.symm := by
    change Continuous e.symm
    exact hecont.continuous_symm_of_equiv_compact_to_t2
  let econt : ClassFormation.ZHat ≃ₜ+ ZP Set.univ :=
    { eadd with
      continuous_toFun := zHatToZP_continuous
      continuous_invFun := heinv }
  exact econt.symm

@[simp] theorem zpZHatEquiv_intCast (a : ℤ) :
    zpZHatEquiv (a : ZP Set.univ) = (a : ClassFormation.ZHat) := by
  apply zpZHatEquiv.symm.injective
  simp only [ContinuousAddEquiv.symm_apply_apply]
  change (a : ZP Set.univ) = zHatToZP (a : ClassFormation.ZHat)
  simp

/-- Multiplicative presentation used by the degree datum. -/
def zpZHatMulEquiv : Multiplicative (ZP Set.univ) ≃ₜ*
    Multiplicative ClassFormation.ZHat := by
  let e := zpZHatEquiv.toAddEquiv.toMultiplicative
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact continuous_ofAdd.comp (zpZHatEquiv.continuous.comp continuous_toAdd)
  · exact continuous_ofAdd.comp (zpZHatEquiv.symm.continuous.comp continuous_toAdd)

@[simp] theorem zpZHatMulEquiv_intCast (a : ℤ) :
    zpZHatMulEquiv (Multiplicative.ofAdd (a : ZP Set.univ)) =
      Multiplicative.ofAdd (a : ClassFormation.ZHat) := by
  exact congrArg Multiplicative.ofAdd (zpZHatEquiv_intCast a)

end
end LeanNTBench.ClassField


namespace NT0315ZHatClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open ClassFormation
noncomputable section

def modelZPEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

def modelZHatEquiv : ZHatModel ≃+ ZHat :=
  modelZPEquiv.trans zpZHatEquiv.toAddEquiv

theorem modelZHatEquiv_intCast (a : ℤ) :
    modelZHatEquiv (a : ZHatModel) = (a : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (a : ZHatModel)) = (a : ZHat)
  have h : modelZPEquiv (a : ZHatModel) = (a : ZP Set.univ) := by
    funext p
    rfl
  rw [h, zpZHatEquiv_intCast]

theorem modelZHatEquiv_nsmul (n : ℕ) (z : ZHatModel) :
    modelZHatEquiv (n • z) = n • modelZHatEquiv z :=
  map_nsmul modelZHatEquiv n z

def modelMul (n : ℕ) : ZHatModel →+ ZHatModel :=
  n • AddMonoidHom.id ZHatModel

theorem modelMul_apply (n : ℕ) (z : ZHatModel) : modelMul n z = n • z :=
  rfl

theorem subgroup_eq_mul_range (H : AddSubgroup ZHatModel)
    (hH : H.index ≠ 0) : H = (modelMul H.index).range := by
  let E := modelZHatEquiv
  have hidx : (H.map E.toAddMonoidHom).index = H.index :=
    H.index_map_equiv E
  have hclass := NT0315Profinite.zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H.map E.toAddMonoidHom) (by rw [hidx]; exact hH)
  rw [hidx] at hclass
  ext z
  constructor
  · intro hz
    have hzE : E z ∈ H.map E.toAddMonoidHom := ⟨z, hz, rfl⟩
    rw [hclass] at hzE
    obtain ⟨w, hw⟩ := hzE
    refine ⟨E.symm w, ?_⟩
    change NT0315Profinite.zHatMulNat H.index w = E z at hw
    change H.index • E.symm w = z
    apply E.injective
    rw [map_nsmul, E.apply_symm_apply]
    exact hw
  · rintro ⟨w, hw⟩
    have hwE : E z ∈ H.map E.toAddMonoidHom := by
      rw [hclass]
      refine ⟨E w, ?_⟩
      change H.index • w = z at hw
      change NT0315Profinite.zHatMulNat H.index (E w) = E z
      rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
      exact congrArg E hw
    obtain ⟨v, hv, hEq⟩ := hwE
    exact E.injective hEq ▸ hv

def divideB (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    B →+ ZHat := by
  let E := modelZHatEquiv
  let n := B.index
  let f : B →+ ZHat := E.toAddMonoidHom.comp B.subtype
  have hf (b : B) : f b ∈ (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range := by
    have hmem : b.1 ∈ (modelMul B.index).range :=
      (subgroup_eq_mul_range B hB).le b.2
    obtain ⟨w, hw⟩ := hmem
    refine ⟨E w, ?_⟩
    change n • w = b.1 at hw
    change NT0315Profinite.zHatMulNat n (E w) = E b.1
    rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
    exact congrArg E hw
  exact (NT0315Profinite.zHatDivide n (Nat.pos_of_ne_zero hB)).toAddMonoidHom.comp
    (f.codRestrict (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range hf)

theorem divideB_spec (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (b : B) : NT0315Profinite.zHatMulNat B.index (divideB B hB b) = modelZHatEquiv b.1 := by
  unfold divideB
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply,
    AddSubgroup.subtype_apply]
  exact NT0315Profinite.zHatMulNat_zHatDivide _ _ _

theorem divideB_surjective (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    Function.Surjective (divideB B hB) := by
  intro z
  let w : ZHatModel := modelZHatEquiv.symm z
  have hw : B.index • w ∈ B := by
    exact (subgroup_eq_mul_range B hB).symm.le ⟨w, rfl⟩
  let b : B := ⟨B.index • w, hw⟩
  refine ⟨b, ?_⟩
  apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
  rw [divideB_spec]
  change modelZHatEquiv (B.index • w) = NT0315Profinite.zHatMulNat B.index z
  rw [map_nsmul, NT0315Profinite.zHatMulNat_apply]
  simp [w]

def reduceB (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : B →+ ZMod (A.relIndex B) :=
  (zHatReduction (A.relIndex B) (Nat.pos_of_ne_zero hf)).toAddMonoidHom.comp
    (divideB B hB)

theorem reduceB_surjective (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : Function.Surjective (reduceB A B hB hf) := by
  exact (NT0315Profinite.zHatReduction_surjective _ (Nat.pos_of_ne_zero hf)).comp
    (divideB_surjective B hB)

theorem reduceB_ker (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (reduceB A B hB hf).ker = A.comap B.subtype := by
  let n := B.index
  let f := A.relIndex B
  have hAindex : A.index = f * n := (AddSubgroup.relIndex_mul_index hAB).symm
  have hA : A.index ≠ 0 := by rw [hAindex]; exact mul_ne_zero hf hB
  have hclassA := subgroup_eq_mul_range A hA
  ext b
  constructor
  · intro hb
    have hred : zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0 := hb
    have hmem : divideB B hB b ∈ (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
      rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
      exact hred
    obtain ⟨w, hw⟩ := hmem
    have hEb : modelZHatEquiv b.1 = (f * n) • w := by
      rw [← divideB_spec B hB b, ← hw]
      change n • (f • w) = (f * n) • w
      rw [smul_smul, mul_comm]
    have hbVal : b.1 = A.index • modelZHatEquiv.symm w := by
      apply modelZHatEquiv.injective
      rw [hAindex, map_nsmul, modelZHatEquiv.apply_symm_apply]
      exact hEb
    have hmemA : b.1 ∈ A := by
      apply hclassA.symm.le
      exact ⟨modelZHatEquiv.symm w, hbVal.symm⟩
    exact hmemA
  · intro hb
    have hbA : b.1 ∈ (modelMul A.index).range := hclassA.le hb
    obtain ⟨w, hw⟩ := hbA
    have hdiv : divideB B hB b = f • modelZHatEquiv w := by
      apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
      rw [divideB_spec B hB b, NT0315Profinite.zHatMulNat_apply]
      change A.index • w = b.1 at hw
      rw [← hw, hAindex, map_nsmul, mul_comm f n, mul_smul]
    change zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0
    rw [hdiv, map_nsmul]
    simp

def quotientClass (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (B ⧸ A.comap B.subtype) ≃+ ZMod (A.relIndex B) := by
  let r := reduceB A B hB hf
  have hker : r.ker = A.comap B.subtype := reduceB_ker A B hAB hB hf
  let e : (B ⧸ A.comap B.subtype) →+ ZMod (A.relIndex B) :=
    QuotientAddGroup.lift (A.comap B.subtype) r (by rw [← hker])
  apply AddEquiv.ofBijective e
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn' with | _ x =>
      induction y using Quotient.inductionOn' with | _ y =>
        apply QuotientAddGroup.eq.mpr
        change -x + y ∈ A.comap B.subtype
        rw [← hker]
        change r (-x + y) = 0
        simpa only [map_add, map_neg, neg_add_eq_zero] using hxy
  · intro z
    obtain ⟨b, hb⟩ := reduceB_surjective A B hB hf z
    exact ⟨QuotientAddGroup.mk b, hb⟩

theorem quotientClass_apply (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    quotientClass A B hAB hB hf (QuotientAddGroup.mk b) =
      reduceB A B hB hf b := by
  unfold quotientClass
  rfl

theorem modelZHatEquiv_natCast (n : ℕ) :
    modelZHatEquiv (n : ZHatModel) = (n : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (n : ZHatModel)) = (n : ZHat)
  have h : modelZPEquiv (n : ZHatModel) = (n : ZP Set.univ) := by
    funext p
    rfl
  rw [h]
  simpa using zpZHatEquiv_intCast (n : ℤ)

theorem quotientClass_spec (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    (QuotientAddGroup.mk b.1 : ZHatModel ⧸ A) =
      QuotientAddGroup.mk
        (B.index • ((quotientClass A B hAB hB hf
          (QuotientAddGroup.mk b)).val : ZHatModel)) := by
  let f := A.relIndex B
  rw [quotientClass_apply]
  letI : NeZero f := ⟨hf⟩
  have hdiff : divideB B hB b -
      ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat) ∈
      (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
    rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
    change zHatReduction f (Nat.pos_of_ne_zero hf)
      (divideB B hB b -
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat)) = 0
    rw [map_sub]
    have hcast : zHatReduction f (Nat.pos_of_ne_zero hf)
        (((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℕ) : ZHat) =
        zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) := by
      have := NT0315Profinite.zHatReduction_int f (Nat.pos_of_ne_zero hf)
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℤ)
      simpa using this.trans (by
        simpa only [Int.cast_natCast] using
          ZMod.natCast_zmod_val
            (zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)))
    rw [hcast]
    simp
  obtain ⟨w, hw⟩ := hdiff
  apply QuotientAddGroup.eq.mpr
  have hval : b.1 = B.index • modelZHatEquiv.symm (divideB B hB b) := by
    apply modelZHatEquiv.injective
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
    exact (divideB_spec B hB b).symm
  have hdiffModel : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) =
      A.index • modelZHatEquiv.symm w := by
    rw [hval]
    have heq : divideB B hB b -
        ((reduceB A B hB hf b).val : ZHat) =
        f • w := by simpa [NT0315Profinite.zHatMulNat_apply] using hw.symm
    apply modelZHatEquiv.injective
    rw [map_sub, map_nsmul, map_nsmul, modelZHatEquiv_natCast,
      modelZHatEquiv.apply_symm_apply]
    rw [← smul_sub, heq, smul_smul, mul_comm]
    rw [← AddSubgroup.relIndex_mul_index hAB]
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
  change -(b.1) + B.index • _ ∈ A
  have hmem : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) ∈ A := by
    have hclass := subgroup_eq_mul_range A (by
      rw [← AddSubgroup.relIndex_mul_index hAB]
      exact mul_ne_zero hf hB)
    apply hclass.symm.le
    exact ⟨modelZHatEquiv.symm w, hdiffModel.symm⟩
  convert A.neg_mem hmem using 1
  abel


end
end NT0315ZHatClassification


/- The coset and deck-quotient construction below is adapted from the
standalone reference proof `solutions/Neukirch_ANT_IV_6_Ex8.lean` (NT-0321),
specialized here to the shared `BSet` interface. -/

namespace Neukirch_ANT_IV_6_Ex16
namespace Sec6B.IV_6_ex16

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open DegreeModulation CategoryTheory

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def cosetRight (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) : G ⧸ H → G ⧸ H :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ H))
    (by
    intro a b hab
    have habH : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have habK : a⁻¹ * b ∈ K := hHK habH
    have hq : (⟨a⁻¹ * b, habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem (⟨a⁻¹ * b, habK⟩ : K) hq (⟨t, ht⟩ : K)
    have hcH : t * (a⁻¹ * b) * t⁻¹ ∈ H := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    apply QuotientGroup.eq.mpr
    convert hcH using 1 <;> group)

private theorem cosetRight_mk (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) :
    cosetRight G H K hHK t ht (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) := rfl

private theorem cosetRight_smul (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) (q : G ⧸ H) :
    cosetRight G H K hHK t ht (g • q) = g • cosetRight G H K hHK t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_bijective (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) :
    Function.Bijective (cosetRight G H K hHK t ht) := by
  let s := cosetRight G H K hHK t⁻¹ (K.inv_mem ht)
  have hs (q : G ⧸ H) : s (cosetRight G H K hHK t ht q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * t⁻¹) * (t⁻¹)⁻¹) = QuotientGroup.mk a
    congr 1
    group
  have ht' (q : G ⧸ H) : cosetRight G H K hHK t ht (s q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * (t⁻¹)⁻¹) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group
  exact ⟨Function.LeftInverse.injective hs, Function.RightInverse.surjective ht'⟩

private noncomputable def quotientOrbitEquiv (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) : G ⧸ MulAction.stabilizer G x ≃ α :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x) ⟨
    MulAction.injective_ofQuotientStabilizer G x,
    fun y => let ⟨g, hg⟩ := htrans x y; ⟨QuotientGroup.mk g, by simpa using hg⟩⟩

private theorem quotientOrbitEquiv_smul (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) (g : G)
    (q : G ⧸ MulAction.stabilizer G x) :
    quotientOrbitEquiv G α x htrans (g • q) = g • quotientOrbitEquiv G α x htrans q :=
  MulAction.ofQuotientStabilizer_smul G x g q

private noncomputable def deckOfStabilizer {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) : ↥(deck G f) := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  let e : Equiv.Perm X.carrier := E.symm.trans (R.trans E)
  refine ⟨e, ?_⟩
  constructor
  · intro g a
    change E (R (E.symm (g • a))) = g • E (R (E.symm a))
    have hE (q : G ⧸ H) : E (g • q) = g • E q := by
      simpa [E] using quotientOrbitEquiv_smul G X.carrier x htransX g q
    rw [← hE]
    apply congrArg E
    have hsymm : E.symm (g • a) = g • E.symm a := by
      apply E.injective
      simp only [Equiv.apply_symm_apply]
      rw [hE, Equiv.apply_symm_apply]
    rw [hsymm]
    exact cosetRight_smul G H K hHK t ht g (E.symm a)
  · intro a
    obtain ⟨g, rfl⟩ := htransX x a
    have hs : E.symm (g • x) = QuotientGroup.mk g := by
      apply E.injective
      simp [E, quotientOrbitEquiv]
    change f.1 (E (R (E.symm (g • x)))) = f.1 (g • x)
    rw [hs]
    change f.1 (E (R (QuotientGroup.mk g))) = f.1 (g • x)
    rw [show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
      simp [R, cosetRight_mk]]
    change f.1 ((g * t⁻¹) • x) = f.1 (g • x)
    rw [f.2, f.2, mul_smul]
    have htfix : t • f.1 x = f.1 x := MulAction.mem_stabilizer_iff.mp ht
    have htinverse : t⁻¹ • f.1 x = f.1 x := by
      calc
        t⁻¹ • f.1 x = t⁻¹ • (t • f.1 x) := congrArg (t⁻¹ • ·) htfix.symm
        _ = f.1 x := inv_smul_smul t _
    rw [htinverse]

@[simp] private theorem deckOfStabilizer_apply_base {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) :
    (deckOfStabilizer G htransX f x hHK t ht).1 x = t⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  change E (R (E.symm x)) = t⁻¹ • x
  have hs : E.symm x = QuotientGroup.mk (1 : G) := by
    apply E.injective
    simp [E, quotientOrbitEquiv]
  rw [hs]
  change E (R (QuotientGroup.mk (1 : G))) = t⁻¹ • x
  rw [show R (QuotientGroup.mk (1 : G)) = QuotientGroup.mk ((1 : G) * t⁻¹) by
    simp [R, cosetRight_mk]]
  simp only [one_mul]
  change MulAction.ofQuotientStabilizer G x
    (QuotientGroup.mk t⁻¹) = t⁻¹ • x
  exact MulAction.ofQuotientStabilizer_mk G x t⁻¹

private theorem stabilizer_le {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) := by
  intro σ hσ
  change σ • f.1 x = f.1 x
  rw [← f.2 σ x, hσ]

private theorem degree_one (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul] at h
  exact (add_left_cancel (a := d 1) (by simpa using h.symm))

private theorem degree_inv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (g : G) :
    d g⁻¹ = -d g := by
  have h := hd g g⁻¹
  rw [mul_inv_cancel, degree_one G d hd] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The stabilizer quotient is abelian once unramifiedness has identified the
two inertia subgroups. This is the algebraic step that lets the canonical deck
quotient be used without retaining an opposite group. -/
private theorem stabilizerQuotient_commutative
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hI : dKernel G d hd ⊓ MulAction.stabilizer G x =
      dKernel G d hd ⊓ MulAction.stabilizer G (f.1 x))
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∀ a b : ↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)),
      a * b = b * a := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  intro a b
  refine Quotient.inductionOn₂' a b ?_
  intro s t
  apply QuotientGroup.eq.mpr
  change ((s : K) * (t : K))⁻¹ * ((t : K) * (s : K)) ∈ N
  have hk : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ dKernel G d hd := by
    change d (((s : G) * (t : G))⁻¹ * ((t : G) * (s : G))) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hK : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ K := by
    exact K.mul_mem (K.inv_mem (K.mul_mem s.2 t.2)) (K.mul_mem t.2 s.2)
  have hi : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈
      dKernel G d hd ⊓ H := by
    rw [hI]
    exact ⟨hk, hK⟩
  exact hi.2

private theorem galois_of_normal {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) : IsGaloisMap G f := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  letI : (H.subgroupOf K).Normal := hnormal
  refine ⟨hX, hY, ?_⟩
  intro a b hab
  obtain ⟨g, hg⟩ := hX.2 x a
  obtain ⟨h, hh⟩ := hX.2 x b
  have hpoints : g • f.1 x = h • f.1 x := by
    rw [← f.2, ← f.2, hg, hh, hab]
  let t := h⁻¹ * g
  have ht : t ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    dsimp [t]
    rw [mul_smul, hpoints, inv_smul_smul]
  let e := deckOfStabilizer G hX.2 f x hHK t ht
  refine ⟨e.1, e.2, ?_⟩
  rw [← hg, ← hh]
  change e.1 (g • x) = h • x
  rw [e.2.1, deckOfStabilizer_apply_base]
  dsimp [t]
  simp [mul_smul]

private theorem deckQuotientEquiv {X Y : BSet G} (hX : IsConn G X)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∃ φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
        ↥(deck G f),
      ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
        (φ (QuotientGroup.mk σ)).1 x = (σ : G)⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  have dext (d₁ d₂ : ↥(deck G f)) (hx : d₁.1 x = d₂.1 x) : d₁ = d₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨g, rfl⟩ := hX.2 x a
    rw [d₁.2.1, d₂.2.1, hx]
  let ψ : K →* ↥(deck G f) := {
    toFun := fun t => deckOfStabilizer G hX.2 f x hHK t.1 t.2
    map_one' := by
      apply dext
      simp
    map_mul' := by
      intro a b
      apply dext
      change (deckOfStabilizer G hX.2 f x hHK (a * b).1 (mul_mem a.2 b.2)).1 x =
        ((deckOfStabilizer G hX.2 f x hHK a.1 a.2) *
          (deckOfStabilizer G hX.2 f x hHK b.1 b.2)).1 x
      rw [deckOfStabilizer_apply_base]
      change (a.1 * b.1)⁻¹ • x =
        (deckOfStabilizer G hX.2 f x hHK a.1 a.2).1
          ((deckOfStabilizer G hX.2 f x hHK b.1 b.2).1 x)
      rw [deckOfStabilizer_apply_base, (deckOfStabilizer G hX.2 f x hHK a.1 a.2).2.1,
        deckOfStabilizer_apply_base]
      simp [mul_smul]
  }
  have hNker : N ≤ ψ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK n.1 n.2).1 x = x
    rw [deckOfStabilizer_apply_base]
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hn
    calc
      (n : G)⁻¹ • x = (n : G)⁻¹ • ((n : G) • x) :=
        congrArg ((n : G)⁻¹ • ·) hnfix.symm
      _ = x := inv_smul_smul (n : G) x
  let φ0 : (K ⧸ N) →* ↥(deck G f) := QuotientGroup.lift N ψ hNker
  have hsurj : Function.Surjective φ0 := by
    intro e
    obtain ⟨g, hg⟩ := hX.2 x (e.1 x)
    have hgK : g ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2, hg, e.2.2]
    refine ⟨QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩, ?_⟩
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK g⁻¹ (K.inv_mem hgK)).1 x = e.1 x
    rw [deckOfStabilizer_apply_base]
    simpa using hg
  have hinj : Function.Injective φ0 := by
    intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂' q₁ q₂ ?_
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hbase := congrArg (fun e : ↥(deck G f) => e.1 x) hab
    have hbase' : (a : G)⁻¹ • x = (b : G)⁻¹ • x := by
      simpa [φ0, QuotientGroup.lift_mk, ψ] using hbase
    have hba : (b : G) * (a : G)⁻¹ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, hbase', smul_inv_smul]
    have hqN : (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) ∈ N := hba
    have hc := (show N.Normal from inferInstance).conj_mem
      (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) hqN
      (⟨(a : G)⁻¹, K.inv_mem a.2⟩ : K)
    change ((a : K)⁻¹ * b) ∈ N
    have hc' := Subgroup.mem_subgroupOf.mp hc
    change (a : G)⁻¹ * ((b : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ ∈ H at hc'
    simpa [mul_assoc] using hc'
  let φ : (K ⧸ N) ≃* ↥(deck G f) := MulEquiv.ofBijective φ0 ⟨hinj, hsurj⟩
  refine ⟨φ, ?_⟩
  intro σ
  change (deckOfStabilizer G hX.2 f x hHK σ.1 σ.2).1 x = (σ : G)⁻¹ • x
  exact deckOfStabilizer_apply_base G hX.2 f x hHK σ.1 σ.2

private def degreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := congrArg Multiplicative.ofAdd (degree_one G d hd)
  map_mul' σ τ := congrArg Multiplicative.ofAdd (hd σ τ)

private theorem dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

private theorem dImg_mono (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  exact Set.image_mono (stabilizer_le G f x)

private noncomputable def stabilizerDegreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    ↥(MulAction.stabilizer G (f.1 x)) →*
      Multiplicative (↥(dImg G d (f.1 x)) ⧸
        (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  have hxy : Dx ≤ Dy := dImg_mono G d f x
  let h : Additive ↥(MulAction.stabilizer G (f.1 x)) →+ Dy := {
    toFun := fun σ => ⟨d σ.toMul.1, by
      apply AddSubgroup.subset_closure
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩⟩
    map_zero' := Subtype.ext (degree_one G d hd)
    map_add' := fun σ τ => Subtype.ext (hd σ.toMul.1 τ.toMul.1) }
  refine {
    toFun := fun σ => Multiplicative.ofAdd
      (QuotientAddGroup.mk (h (Additive.ofMul σ)))
    map_one' := by
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_zero)
    map_mul' := by
      intro σ τ
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_add (Additive.ofMul σ) (Additive.ofMul τ)) }

private theorem stabilizerDegreeHom_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    Function.Surjective (stabilizerDegreeHom G d hd f x) := by
  intro z
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  letI : (Dx.addSubgroupOf Dy).Normal := inferInstance
  change ∃ σ, stabilizerDegreeHom G d hd f x σ = z
  let q : Dy ⧸ Dx.addSubgroupOf Dy := Multiplicative.toAdd z
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q
  have hz : z = Multiplicative.ofAdd (QuotientAddGroup.mk a) := by
    change q = QuotientAddGroup.mk a
    exact ha.symm
  subst z
  obtain ⟨σ, hσ, hdσ⟩ : ∃ σ : G,
      σ ∈ MulAction.stabilizer G (f.1 x) ∧ d σ = a.1 := by
    have ha : (a : ZHatModel) ∈ dImg G d (f.1 x) := a.2
    change (a : ZHatModel) ∈ (dImg G d (f.1 x) : Set ZHatModel) at ha
    rw [dImg_eq_image G d hd] at ha
    rcases ha with ⟨σ, hσ, hdσ⟩
    exact ⟨σ, hσ, hdσ⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  change QuotientAddGroup.mk (⟨d σ, _⟩ : Dy) = QuotientAddGroup.mk a
  exact congrArg QuotientAddGroup.mk (Subtype.ext hdσ)

private theorem stabilizerDegreeHom_ker (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    (stabilizerDegreeHom G d hd f x).ker =
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x)) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let Dx := dImg G d x
  let Dy := dImg G d (f.1 x)
  have hI : dKernel G d hd ⊓ H = dKernel G d hd ⊓ K := by
    apply le_antisymm
    · exact inf_le_inf_left _ (stabilizer_le G f x)
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  ext σ
  constructor
  · intro hσ
    have hdσ : d σ.1 ∈ Dx := by
      have hq :
          QuotientAddGroup.mk (s := Dx.addSubgroupOf Dy) (⟨d σ.1, by
            apply AddSubgroup.subset_closure
            exact ⟨σ.1, σ.2, rfl⟩⟩ : Dy) = 0 := by
        simpa [stabilizerDegreeHom] using hσ
      exact (AddSubgroup.mem_addSubgroupOf).mp
        ((QuotientAddGroup.eq_zero_iff _).mp hq)
    change d σ.1 ∈ (dImg G d x : Set ZHatModel) at hdσ
    rw [dImg_eq_image G d hd] at hdσ
    obtain ⟨τ, hτ, hdeg⟩ := hdσ
    have hker : σ.1 * τ⁻¹ ∈ dKernel G d hd := by
      change d (σ.1 * τ⁻¹) = 0
      rw [hd, degree_inv G d hd, hdeg, add_neg_cancel]
    have hK : σ.1 * τ⁻¹ ∈ K := K.mul_mem σ.2 (K.inv_mem ((stabilizer_le G f x) hτ))
    have hH : σ.1 * τ⁻¹ ∈ H := by
      have hi : σ.1 * τ⁻¹ ∈ dKernel G d hd ⊓ H := by
        rw [hI]
        exact ⟨hker, hK⟩
      exact hi.2
    have hh := H.mul_mem hH hτ
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  · intro hσ
    apply MonoidHom.mem_ker.mpr
    have hdσ : d σ.1 ∈ Dx := by
      apply AddSubgroup.subset_closure
      exact ⟨σ.1, hσ, rfl⟩
    change Multiplicative.ofAdd
      (QuotientAddGroup.mk (⟨d σ.1, _⟩ : Dy)) = 1
    exact congrArg Multiplicative.ofAdd
      ((QuotientAddGroup.eq_zero_iff _).mpr hdσ)

private noncomputable def stabilizerDegreeEquiv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
    Multiplicative (↥(dImg G d (f.1 x)) ⧸
      (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let N := (MulAction.stabilizer G x).subgroupOf
    (MulAction.stabilizer G (f.1 x))
  letI : N.Normal := hnormal
  exact QuotientGroup.liftEquiv N (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm

@[simp] private theorem stabilizerDegreeEquiv_mk (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    stabilizerDegreeEquiv G d hd f x hunram hnormal (QuotientGroup.mk σ) =
      stabilizerDegreeHom G d hd f x σ := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  exact QuotientGroup.liftEquiv_mk
    ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)))
    (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm σ

private theorem stabilizer_index_ne_zero {X : BSet G} (x : X.carrier) :
    (MulAction.stabilizer G x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  exact H.index_ne_zero_of_finite

private theorem dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero (stabilizer_index_ne_zero G x) hdvd

private theorem deckDegree_relation (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x))) ≃* ↥(deck G f))
    (hφ : ∀ t : ↥(MulAction.stabilizer G (f.1 x)),
      (φ (QuotientGroup.mk t)).1 x = (t : G)⁻¹ • x)
    (ε : ↥(deck G f)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (he : ε.1 x = σ • x) :
    ∃ t : ↥(MulAction.stabilizer G (f.1 x)),
      φ (QuotientGroup.mk t) = ε ∧ d ((t : G) * σ) ∈ dImg G d x := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (φ.symm ε)
  have hte : φ (QuotientGroup.mk t) = ε := by
    rw [ht]
    simp
  refine ⟨t, hte, ?_⟩
  have htx : (t : G) * σ ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, ← he, ← hte, hφ]
    exact smul_inv_smul (t : G) x
  apply AddSubgroup.subset_closure
  exact ⟨(t : G) * σ, htx, rfl⟩

private theorem stabilizer_normal_of_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := by
  let U := MulAction.stabilizer G x
  let V := MulAction.stabilizer G (f.1 x)
  have hUV : U ≤ V := stabilizer_le G f x
  have hI : dKernel G d hd ⊓ U = dKernel G d hd ⊓ V := by
    apply le_antisymm
    · exact inf_le_inf_left _ hUV
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  rw [Subgroup.normal_subgroupOf_iff hUV]
  intro a b ha hb
  have hk : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd := by
    change d (b * a * b⁻¹ * a⁻¹) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hv : b * a * b⁻¹ * a⁻¹ ∈ V :=
    V.mul_mem (V.mul_mem (V.mul_mem hb (hUV ha)) (V.inv_mem hb))
      (V.inv_mem (hUV ha))
  have hu : b * a * b⁻¹ * a⁻¹ ∈ U := by
    have hi : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd ⊓ U := by
      rw [hI]
      exact ⟨hk, hv⟩
    exact hi.2
  have hm := U.mul_mem hu ha
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

private def negAddEquiv (A : Type*) [AddCommGroup A] : A ≃+ A where
  toFun a := -a
  invFun a := -a
  left_inv a := neg_neg a
  right_inv a := neg_neg a
  map_add' a b := neg_add a b

theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hunram : Unramified G d hd f x) :
    IsGaloisMap G f ∧
    ∃ (e : ↥(deck G f) ≃* Multiplicative (ZMod (inertiaDeg G d f x)))
      (φ : ↥(deck G f)),
      IsInducedDegreeCharacter G d f x e.toMonoidHom ∧
      e φ = Multiplicative.ofAdd (1 : ZMod (inertiaDeg G d f x)) := by
  classical
  let A := dImg G d x
  let B := dImg G d (f.1 x)
  have hAB : A ≤ B := dImg_mono G d f x
  have hB : B.index ≠ 0 := dImg_index_ne_zero G d hd hd_surj (f.1 x)
  have hf : A.relIndex B ≠ 0 := by
    intro hz
    have := AddSubgroup.relIndex_mul_index hAB
    rw [hz, zero_mul] at this
    exact (dImg_index_ne_zero G d hd hd_surj x) this.symm
  have hn := stabilizer_normal_of_unramified G d hd f x hunram
  obtain ⟨φ, hφ⟩ := deckQuotientEquiv G hX f x hn
  let qdeg := stabilizerDegreeEquiv G d hd f x hunram hn
  let qclass := NT0315ZHatClassification.quotientClass A B hAB hB hf
  let qclassMul := qclass.toMultiplicative
  let qneg := (negAddEquiv (ZMod (A.relIndex B))).toMultiplicative
  let e : ↥(deck G f) ≃* Multiplicative (ZMod (A.relIndex B)) :=
    φ.symm.trans (qdeg.trans (qclassMul.trans qneg))
  have hechar : IsInducedDegreeCharacter G d f x e.toMonoidHom := by
    intro ε σ hσ he
    obtain ⟨t, hte, hdeg⟩ := deckDegree_relation G d hd f x hn φ hφ ε σ hσ he
    have hsum : (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ A) =
        QuotientAddGroup.mk (-(d (t : G))) := by
      apply QuotientAddGroup.eq.mpr
      change -d σ + -d (t : G) ∈ A
      have hneg : -(d ((t : G) * σ)) ∈ A := A.neg_mem hdeg
      simpa only [hd, neg_add_rev, add_comm] using hneg
    rw [hsum]
    have hspec := NT0315ZHatClassification.quotientClass_spec A B hAB hB hf
      (⟨-d (t : G), B.neg_mem (by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩)⟩ : B)
    rw [hspec]
    have hcoord : qclass (QuotientAddGroup.mk
        (⟨-d (t : G), B.neg_mem (by
          apply AddSubgroup.subset_closure
          exact ⟨(t : G), t.2, rfl⟩)⟩ : B)) =
        Multiplicative.toAdd (e ε) := by
      subst ε
      let bt : B := ⟨d (t : G), by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩⟩
      have hnegmk : (QuotientAddGroup.mk (⟨-d (t : G), B.neg_mem bt.2⟩ : B) :
          B ⧸ A.comap B.subtype) = -(QuotientAddGroup.mk bt) := rfl
      rw [hnegmk, map_neg]
      have heval : Multiplicative.toAdd (e (φ (QuotientGroup.mk t))) =
          -(qclass (QuotientAddGroup.mk bt)) := by
        change Multiplicative.toAdd
          (qneg (qclassMul (qdeg (φ.symm (φ (QuotientGroup.mk t)))))) = _
        rw [φ.symm_apply_apply, stabilizerDegreeEquiv_mk]
        change -(qclass (QuotientAddGroup.mk
          (⟨d (t : G), by
            apply AddSubgroup.subset_closure
            exact ⟨(t : G), t.2, rfl⟩⟩ : B))) = _
        rfl
      rw [heval]
    simpa [absoluteDegree, A, B] using
      congrArg (fun z : ZMod (A.relIndex B) =>
        (QuotientAddGroup.mk (B.index • (z.val : ZHatModel)) : ZHatModel ⧸ A)) hcoord
  refine ⟨galois_of_normal G hX hY f x hn, ?_⟩
  have hone : Function.Surjective e := e.surjective
  obtain ⟨frobenius, hfrob⟩ := hone
    (Multiplicative.ofAdd (1 : ZMod (A.relIndex B)))
  exact ⟨e, frobenius, hechar, hfrob⟩

end Sec6B.IV_6_ex16
end Neukirch_ANT_IV_6_Ex16


end NT0318Inline17

/- Inlined, preserving attribution, from .workspace/tmp/NT0318JointFrobeniusLiftActual.lean. -/
section NT0318Inline18

/- Adapted from the existing NT0317Open scratch proof; attribution retained for
the positive deck lift and openness arguments. -/

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory












namespace NT0317Open
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private noncomputable def degreeMul (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative (ZP Set.univ) where
  toFun σ := Multiplicative.ofAdd (NT0315ZHatClassification.modelZPEquiv (d σ))
  map_one' := by
    have h := hd 1 1
    rw [one_mul] at h
    have hd1 : d 1 = 0 := (add_left_cancel (a := d 1) (by simpa using h.symm))
    simp [hd1]
  map_mul' σ τ := by simp [hd, map_add]

private theorem degreeMul_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hs : Function.Surjective d) : Function.Surjective (degreeMul G d hd) := by
  intro z
  obtain ⟨g, hg⟩ := hs (NT0315ZHatClassification.modelZPEquiv.symm z.toAdd)
  refine ⟨g, ?_⟩
  apply Multiplicative.ext
  simpa [degreeMul, hg]

private theorem degreeMul_continuous (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hc : Continuous d) : Continuous (degreeMul G d hd) := by
  change Continuous (fun σ : G => NT0315ZHatClassification.modelZPEquiv (d σ))
  exact continuous_pi (fun p => (continuous_apply p.1).comp hc)

private theorem inertia_eq_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    inertiaSub G d hd x =
      unramifiedSubgroup (degreeMul G d hd)
        ⟨MulAction.stabilizer G x, X.cont x⟩ := by
  ext g
  simp [inertiaSub, dKernel, unramifiedSubgroup, degreeMul, and_comm]

private theorem dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
    Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

private theorem dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero H.index_ne_zero_of_finite hdvd

private theorem positive_representative
    (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (z : B) :
    ∃ n : ℕ, 0 < n ∧ z.1 - ((n * B.index : ℕ) : ZHatModel) ∈ A := by
  have hf : A.relIndex B ≠ 0 := by
    intro hz
    have hindex := AddSubgroup.relIndex_mul_index hAB
    rw [hz, zero_mul] at hindex
    exact hA hindex.symm
  let q := NT0315ZHatClassification.quotientClass A B hAB hB hf
    (QuotientAddGroup.mk z)
  let n := q.val + A.relIndex B
  refine ⟨n, Nat.add_pos_right _ (Nat.pos_of_ne_zero hf), ?_⟩
  have hspec := NT0315ZHatClassification.quotientClass_spec A B hAB hB hf z
  have hdiff : z.1 - B.index • (q.val : ZHatModel) ∈ A := by
    simpa only [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hspec.symm
  have hperiod : (A.relIndex B * B.index : ℕ) • (1 : ZHatModel) ∈ A := by
    rw [AddSubgroup.relIndex_mul_index hAB]
    exact A.nsmul_index_mem 1
  have hdiff' : z.1 - B.index • (q.val : ZHatModel) -
      ((A.relIndex B * B.index : ℕ) : ZHatModel) ∈ A := by
    simpa [nsmul_eq_mul] using A.sub_mem hdiff hperiod
  convert hdiff' using 1
  push_cast
  dsimp [n]
  rw [Nat.cast_add]
  simp only [nsmul_eq_mul]
  ring

theorem positive_deck_lift
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    ∃ σ : G, σ ∈ MulAction.stabilizer G (f.1 x) ∧ ε.val x = σ • x ∧
      ∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let A := dImg G d x
  let B := dImg G d (f.1 x)
  have hHK : H ≤ K := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 g x, (MulAction.mem_stabilizer_iff.mp hg)]
  have hAB : A ≤ B := by
    apply AddSubgroup.closure_mono
    exact Set.image_mono hHK
  obtain ⟨σ₀, hσ₀x⟩ := hf.1.2 x (ε.val x)
  have hσ₀K : σ₀ ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← f.2 σ₀ x, hσ₀x, ε.property.2]
  have hzB : d σ₀ ∈ B := by
    change d σ₀ ∈ dImg G d (f.1 x)
    exact AddSubgroup.subset_closure ⟨σ₀, hσ₀K, rfl⟩
  obtain ⟨n, hn, hnA⟩ := positive_representative A B hAB
    (dImg_index_ne_zero G d hd hd_surj x)
    (dImg_index_ne_zero G d hd hd_surj (f.1 x)) ⟨d σ₀, hzB⟩
  have hnH : d σ₀ - ((n * B.index : ℕ) : ZHatModel) ∈
      d '' (H : Set G) := by
    rw [← dImg_eq_image G d hd]
    exact hnA
  obtain ⟨η, hηH, hηd⟩ := hnH
  let σ := σ₀ * η⁻¹
  refine ⟨σ, K.mul_mem hσ₀K (K.inv_mem (hHK hηH)), ?_, n, hn, ?_⟩
  · change ε.val x = (σ₀ * η⁻¹) • x
    rw [mul_smul]
    have hηfix : η⁻¹ • x = x := MulAction.mem_stabilizer_iff.mp (H.inv_mem hηH)
    rw [hηfix]
    exact hσ₀x.symm
  · change d (σ₀ * η⁻¹) = _
    have hηinv : d η⁻¹ = -d η := by
      have h1 : d 1 = 0 := by
        have h11 := hd 1 1
        rw [one_mul] at h11
        exact add_left_cancel (a := d 1) (by simpa using h11.symm)
      have hh := hd η η⁻¹
      rw [mul_inv_cancel, h1] at hh
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh.symm)
    rw [hd, hηinv, hηd]
    change d σ₀ + -(d σ₀ - ((n * B.index : ℕ) : ZHatModel)) = _
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    simp [B, DegreeModulation.absoluteDegree]

theorem auxiliary_isOpen
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (n : ℕ) (hn : 0 < n)
    (hds : d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) :
    IsOpen (((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure :
      Subgroup G) : Set G) := by
  let dx := degreeMul G d hd
  let M : OpenSubgroup G := ⟨MulAction.stabilizer G x, X.cont x⟩
  letI : Fintype X.carrier := Fintype.ofFinite _
  let q := Nat.card (Equiv.Perm X.carrier)
  have hq : q ≠ 0 := Nat.card_pos.ne'
  have hsq : σ ^ q ∈ M := by
    apply MulAction.mem_stabilizer_iff.mpr
    have hp : (MulAction.toPerm σ : Equiv.Perm X.carrier) ^ q = 1 := pow_card_eq_one'
    have hp' := Equiv.congr_fun hp x
    change ((MulAction.toPermHom G X.carrier σ) ^ q) x = x at hp'
    rw [← map_pow (MulAction.toPermHom G X.carrier) σ q] at hp'
    exact hp'
  have hn' : n * DegreeModulation.absoluteDegree G d (f.1 x) ≠ 0 := by
    apply mul_ne_zero hn.ne'
    exact dImg_index_ne_zero G d hd hd_surj (f.1 x)
  have hds' : dx σ = Multiplicative.ofAdd
      ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZP Set.univ) := by
    apply Multiplicative.ext
    change NT0315ZHatClassification.modelZPEquiv (d σ) = _
    rw [hds]
    rfl
  have hopen := zpowers_unramified_closure_isOpen dx
    (degreeMul_continuous G d hd hd_cont)
    (degreeMul_surjective G d hd hd_surj) M σ q hq hsq
    (n * DegreeModulation.absoluteDegree G d (f.1 x)) hn' hds'
  have heq : inertiaSub G d hd x = unramifiedSubgroup dx M := by
    exact inertia_eq_unramified G d hd x
  rw [heq]
  simpa [Subgroup.topologicalClosure_coe, dx, M] using hopen

private theorem dImg_mono_tower (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  exact Set.image_mono (stabilizer_le_map G f x)

theorem absoluteDegree_dvd_tower (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    DegreeModulation.absoluteDegree G d (f.1 x) ∣
      DegreeModulation.absoluteDegree G d x :=
  AddSubgroup.index_dvd_of_le (dImg_mono_tower G d f x)

theorem positive_degree_condition_tower (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hsrc : DegreeModulation.absoluteDegree G d x ≠ 0) (σ : G)
    (hdeg : ∃ n : ℕ, 0 < n ∧
      d σ = ((n * DegreeModulation.absoluteDegree G d x : ℕ) : ZHatModel)) :
    ∃ n : ℕ, 0 < n ∧
      d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel) := by
  obtain ⟨n, hn, hσ⟩ := hdeg
  obtain ⟨k, hk⟩ := absoluteDegree_dvd_tower G d f x
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := Nat.eq_zero_of_not_pos h
    simp [hk, hz] at hsrc
  refine ⟨n * k, Nat.mul_pos hn hkpos, ?_⟩
  rw [hσ, hk]
  congr 1
  ring

/-- A single actual deck lift has the required positive Frobenius degree
at both base points of an intermediate tower. -/
theorem joint_positive_deck_lift
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (x : X.carrier) (ε : ↥(deck G f)) :
    ∃ σ : G, σ ∈ MulAction.stabilizer G (f.1 x) ∧ ε.val x = σ • x ∧
      (∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) ∧
      (∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d ((f ≫ g).1 x) : ℕ) : ZHatModel)) := by
  obtain ⟨σ, hσ, hε, hdeg⟩ := positive_deck_lift G d hd hd_surj f hf x ε
  refine ⟨σ, hσ, hε, hdeg, ?_⟩
  exact positive_degree_condition_tower G d g (f.1 x)
    (dImg_index_ne_zero G d hd hd_surj (f.1 x)) σ hdeg

/-- The joint lift generates the actual open Frobenius fixed subgroup
required by the value formula, and this subgroup lies over the intermediate
base. -/
theorem joint_positive_deck_lift_open
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (x : X.carrier) (ε : ↥(deck G f)) :
    ∃ (σ : G) (S : OpenSubgroup G),
      σ ∈ MulAction.stabilizer G (f.1 x) ∧
      ε.val x = σ • x ∧
      (∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) ∧
      (∃ n : ℕ, 0 < n ∧
        d σ = ((n * DegreeModulation.absoluteDegree G d ((f ≫ g).1 x) : ℕ) : ZHatModel)) ∧
      S.toSubgroup ≤ MulAction.stabilizer G (f.1 x) ∧
      S.toSubgroup =
        (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure := by
  obtain ⟨σ, hσ, hε, ⟨n, hn, hdeg⟩, hdegZ⟩ :=
    joint_positive_deck_lift G d hd hd_surj f g hf x ε
  let T : Subgroup G :=
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
  have hTopen : IsOpen (T : Set G) :=
    auxiliary_isOpen G d hd hd_cont hd_surj f x σ hσ n hn hdeg
  let S : OpenSubgroup G := ⟨T, hTopen⟩
  refine ⟨σ, S, hσ, hε, ⟨n, hn, hdeg⟩, hdegZ, ?_, rfl⟩
  apply Subgroup.topologicalClosure_minimal
  · refine sup_le ?_ ?_
    · exact Subgroup.zpowers_le.mpr hσ
    · exact le_trans inf_le_right (stabilizer_le_map G f x)
  · exact (⟨MulAction.stabilizer G (f.1 x),
        (Y.cont (f.1 x))⟩ : OpenSubgroup G).isClosed

end NT0317Open





end NT0318Inline18

/- Inlined, preserving attribution, from .workspace/tmp/NT0318JointLiftFullCompatibilityAssembly.lean. -/
section NT0318Inline19

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The specified reciprocity maps commute with restriction to an intermediate
base cover. The prime element is supplied by the henselian valuation. -/
theorem specifiedReciprocity_tower_compatibility
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f)
    (r_f : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (r_fg : ↥(deck G (f ≫ g)) →*
      Multiplicative (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (hr_f : IsReciprocity G d hd Zmod ιZ A v f r_f)
    (hr_fg : IsReciprocity G d hd Zmod ιZ A v (f ≫ g) r_fg)
    (x : X.carrier) (ε : ↥(deck G f)) :
    Multiplicative.ofAdd (towerNormQuotientPush G A f g
      (Multiplicative.toAdd (r_f ε))) =
      r_fg (deckTowerIncl G f g ε) := by
  obtain ⟨σ, S, hσ, hε, hdegY, hdegZ, hS, hSigma⟩ :=
    NT0317Open.joint_positive_deck_lift_open G d hd hd_cont hd_surj f g hf x ε
  obtain ⟨V, hZint, _, _, hV⟩ := hv
  have hone : (1 : ZHatModel) ∈ V := by simpa using hZint 1
  have hmem : (1 : ZHatModel) ∈
      AddSubgroup.map (ιZ (quotObj G S S.isOpen)
        (quotient_connected G S)).toAddMonoidHom
        (v.app (quotObj G S S.isOpen)).range := by
    rw [hV (quotObj G S S.isOpen) (quotient_connected G S)]
    exact hone
  obtain ⟨b, ⟨π, rfl⟩, hπ⟩ := hmem
  exact specifiedReciprocity_tower_value G d hd Zmod ιZ A v f g r_f r_fg
    hr_f hr_fg x ε σ hσ hε hdegY hdegZ S hS hSigma π hπ

/-- Compatibility for the family in Exercise 19, evaluated on an actual deck
transformation. -/
theorem reciprocityFamily_tower_compatibility
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hfg : IsGaloisMap G (f ≫ g))
    (x : X.carrier) (ε : ↥(deck G f)) :
    Multiplicative.ofAdd (towerNormQuotientPush G A f g
      (Multiplicative.toAdd (r X Y f hf (Abelianization.of ε)))) =
      r X Z (f ≫ g) hfg
        (Abelianization.of (deckTowerIncl G f g ε)) := by
  exact specifiedReciprocity_tower_compatibility G d hd hd_cont hd_surj
    Zmod ιZ hZ A v hv f g hf
    ((r X Y f hf).comp Abelianization.of)
    ((r X Z (f ≫ g) hfg).comp Abelianization.of)
    (hr X Y f hf) (hr X Z (f ≫ g) hfg) x ε

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline19

/- Inlined, preserving attribution, from .workspace/tmp/NT0318RestrictionSquare.lean. -/
section NT0318Inline20

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The auxiliary subgroup grows when the chosen source point is sent through
an equivariant map. -/
theorem auxiliarySubgroup_le
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (σ : G) :
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ≤
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure := by
  apply Subgroup.topologicalClosure_mono
  apply sup_le
  · exact le_sup_left
  · apply le_trans ?_ le_sup_right
    intro τ hτ
    exact ⟨hτ.1, (stabilizer_le_map G f x) hτ.2⟩

/-- Auxiliary subgroups generated by the same element have equal degree images. -/
theorem auxiliarySubgroup_degree_image_eq
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (σ : G) :
    d '' ((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure : Set G) =
      d '' ((Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure : Set G) := by
  let S : Subgroup G :=
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
  let T : Subgroup G :=
    (Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure
  have hST : S ≤ T := auxiliarySubgroup_le G d hd f x σ
  apply Set.Subset.antisymm
  · exact Set.image_mono hST
  · let P : Subgroup G := {
      carrier := d ⁻¹' (d '' (S : Set G))
      one_mem' := ⟨1, S.one_mem, rfl⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨a', ha', hda⟩ := ha
        obtain ⟨b', hb', hdb⟩ := hb
        exact ⟨a' * b', S.mul_mem ha' hb', by rw [hd, hda, hdb, hd]⟩
      inv_mem' := by
        intro a ha
        obtain ⟨a', ha', hda⟩ := ha
        have hd_inv (z : G) : d z⁻¹ = - d z := by
          have h := hd z z⁻¹
          rw [mul_inv_cancel] at h
          have hzero : d (1 : G) = 0 := by
            exact (dKernel G d hd).one_mem
          rw [hzero] at h
          exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h.symm)
        exact ⟨a'⁻¹, S.inv_mem ha', by rw [hd_inv, hd_inv, hda]⟩ }
    have hSclosed : IsClosed (S : Set G) :=
      Subgroup.isClosed_topologicalClosure _
    have himgclosed : IsClosed (d '' (S : Set G)) :=
      (hSclosed.isCompact.image hd_cont).isClosed
    have hPclosed : IsClosed (P : Set G) := himgclosed.preimage hd_cont
    have hbase : Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x) ≤ P := by
      apply sup_le
      · apply (Subgroup.zpowers_le).2
        exact ⟨σ, Subgroup.le_topologicalClosure _
          (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)), rfl⟩
      · intro a ha
        have hzero : d a = 0 := ha.1
        have hzero1 : d (1 : G) = 0 := by
          exact (dKernel G d hd).one_mem
        exact ⟨1, S.one_mem, by rw [hzero, hzero1]⟩
    have hTP : T ≤ P :=
      Subgroup.topologicalClosure_minimal _ hbase hPclosed
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact hTP ha

/-- The map of auxiliary coset covers induced by an inclusion of their open
subgroups. -/
noncomputable def auxiliaryCosetMap
    (S T : OpenSubgroup G) (hST : S.toSubgroup ≤ T.toSubgroup) :
    quotObj G S S.isOpen ⟶ quotObj G T T.isOpen :=
  quotientPointMor G S S.isOpen
    (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) (by
      intro σ hσ
      change σ • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) =
        QuotientGroup.mk (1 : G)
      simp [MulAction.Quotient.smul_mk, QuotientGroup.eq, hST hσ])

/-- The auxiliary coset map preserves the pointed map to the base. -/
theorem auxiliaryCosetMap_point_factor
    (S T : OpenSubgroup G) (hST : S.toSubgroup ≤ T.toSubgroup)
    {Z : BSet G} (z : Z.carrier)
    (hT : T.toSubgroup ≤ MulAction.stabilizer G z) :
    auxiliaryCosetMap G S T hST ≫
      quotientPointMor G T T.isOpen z hT =
      quotientPointMor G S S.isOpen z (hST.trans hT) := by
  apply Subtype.ext
  funext a
  induction a using QuotientGroup.induction_on with
  | _ τ =>
    change quotientPointMap G T z hT
      ((auxiliaryCosetMap G S T hST).1 (QuotientGroup.mk τ)) = τ • z
    have hq : (auxiliaryCosetMap G S T hST).1 (QuotientGroup.mk τ) =
        τ • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) := by
      have hbase : S.toSubgroup ≤ MulAction.stabilizer G
          (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) := by
        intro σ hσ
        change σ • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) =
          QuotientGroup.mk (1 : G)
        simp [MulAction.Quotient.smul_mk, QuotientGroup.eq, hST hσ]
      change quotientPointMap G S (X := quotObj G T T.isOpen)
        (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) hbase
        (QuotientGroup.mk τ) = _
      exact quotientPointMap_mk G S _ _ τ
    rw [hq]
    change quotientPointMap G T z hT (τ • QuotientGroup.mk (1 : G)) = τ • z
    rw [show τ • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) =
      QuotientGroup.mk τ by simp]
    exact quotientPointMap_mk G T z hT τ

/-- The map between auxiliary covers has residue degree one. -/
theorem auxiliaryCosetMap_inertiaDeg_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) (σ : G)
    (S T : OpenSubgroup G)
    (hS : S.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hT : T.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure)
    (hST : S.toSubgroup ≤ T.toSubgroup) :
    inertiaDeg G d (auxiliaryCosetMap G S T hST)
      (QuotientGroup.mk (1 : G) : (quotObj G S S.isOpen).carrier) = 1 := by
  have himage := auxiliarySubgroup_degree_image_eq G d hd hd_cont f x σ
  rw [← hS, ← hT] at himage
  have hdimg : dImg G d (X := quotObj G S S.isOpen)
      (QuotientGroup.mk (1 : G) : (quotObj G S S.isOpen).carrier) =
      dImg G d (X := quotObj G T T.isOpen)
      (QuotientGroup.mk (1 : G) : (quotObj G T T.isOpen).carrier) := by
    have hstabS : MulAction.stabilizer G
        (QuotientGroup.mk (1 : G) : G ⧸ S.toSubgroup) = S.toSubgroup := by
      ext a
      change a • (QuotientGroup.mk (1 : G) : G ⧸ S.toSubgroup) =
        QuotientGroup.mk (1 : G) ↔ a ∈ S.toSubgroup
      simp [QuotientGroup.eq]
    have hstabT : MulAction.stabilizer G
        (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) = T.toSubgroup := by
      ext a
      change a • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) =
        QuotientGroup.mk (1 : G) ↔ a ∈ T.toSubgroup
      simp [QuotientGroup.eq]
    unfold dImg
    change AddSubgroup.closure
        (d '' (MulAction.stabilizer G
          (QuotientGroup.mk (1 : G) : G ⧸ S.toSubgroup) : Set G)) =
      AddSubgroup.closure
        (d '' (MulAction.stabilizer G
          (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) : Set G))
    rw [hstabS, hstabT]
    exact congrArg AddSubgroup.closure himage
  have hmap : (auxiliaryCosetMap G S T hST).1
      (QuotientGroup.mk (1 : G) : (quotObj G S S.isOpen).carrier) =
      (QuotientGroup.mk (1 : G) : (quotObj G T T.isOpen).carrier) := by
    have hbase : S.toSubgroup ≤ MulAction.stabilizer G
        (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) := by
      intro a ha
      change a • (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) =
        QuotientGroup.mk (1 : G)
      simp [MulAction.Quotient.smul_mk, QuotientGroup.eq, hST ha]
    change quotientPointMap G S (X := quotObj G T T.isOpen)
      (QuotientGroup.mk (1 : G) : G ⧸ T.toSubgroup) hbase
      (QuotientGroup.mk (1 : G)) = _
    simp
  unfold inertiaDeg
  rw [hmap, hdimg]
  exact AddSubgroup.relIndex_self _

/-- Formula (5.2) gives the quotient projection square when the prime element
is pushed from the auxiliary cover for the composite to that for the upper
cover. -/
theorem specifiedReciprocity_projection_value
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (rfg : ↥(deck G (f ≫ g)) →*
      Multiplicative (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (rg : ↥(deck G g) →*
      Multiplicative (A.obj Z ⧸ (A.push g).range))
    (hrfg : IsReciprocity G d hd Zmod ιZ A v (f ≫ g) rfg)
    (hrg : IsReciprocity G d hd Zmod ιZ A v g rg)
    (x : X.carrier) (ε : ↥(deck G (f ≫ g)))
    (η : ↥(deck G g)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G ((f ≫ g).1 x))
    (hε : ε.1 x = σ • x)
    (hη : η.1 (f.1 x) = σ • (f.1 x))
    (hdeg : ∃ n : ℕ, 0 < n ∧
      d σ = ((n * absoluteDegree G d ((f ≫ g).1 x) : ℕ) : ZHatModel))
    (S T : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G ((f ≫ g).1 x))
    (hT : T.toSubgroup ≤ MulAction.stabilizer G (g.1 (f.1 x)))
    (hSigmaS : S.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hSigmaT : T.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure)
    (q : quotObj G S S.isOpen ⟶ quotObj G T T.isOpen)
    (hq : q ≫ quotientPointMor G T T.isOpen (g.1 (f.1 x)) hT =
      quotientPointMor G S S.isOpen ((f ≫ g).1 x) hS)
    (π : A.obj (quotObj G S S.isOpen))
    (hπ : ιZ (quotObj G S S.isOpen) (quotient_connected G S)
      (v.app (quotObj G S S.isOpen) π) = 1)
    (hπpush : ιZ (quotObj G T T.isOpen) (quotient_connected G T)
      (v.app (quotObj G T T.isOpen) (A.push q π)) = 1) :
    Multiplicative.ofAdd (towerNormQuotientProjection G A f g
      (Multiplicative.toAdd (rfg ε))) = rg η := by
  have hfull := hrfg x ε σ hσ hε hdeg S hS hSigmaS π hπ
  have hupper := hrg (f.1 x) η σ hσ hη hdeg T hT hSigmaT
    (A.push q π) hπpush
  rw [hfull, toAdd_ofAdd, towerNormQuotientProjection_mk, hupper]
  congr 1
  rw [← hq]
  exact congrArg QuotientAddGroup.mk
    (DFunLike.congr_fun (A.push_comp _ _) π)

/-- The projection formula with its auxiliary map and prime element supplied
by the cover geometry and the henselian valuation. -/
theorem specifiedReciprocity_projection_compatibility
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (rfg : ↥(deck G (f ≫ g)) →*
      Multiplicative (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (rg : ↥(deck G g) →*
      Multiplicative (A.obj Z ⧸ (A.push g).range))
    (hrfg : IsReciprocity G d hd Zmod ιZ A v (f ≫ g) rfg)
    (hrg : IsReciprocity G d hd Zmod ιZ A v g rg)
    (x : X.carrier) (ε : ↥(deck G (f ≫ g)))
    (η : ↥(deck G g)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G ((f ≫ g).1 x))
    (hε : ε.1 x = σ • x)
    (hη : η.1 (f.1 x) = σ • (f.1 x))
    (hdeg : ∃ n : ℕ, 0 < n ∧
      d σ = ((n * absoluteDegree G d ((f ≫ g).1 x) : ℕ) : ZHatModel))
    (S T : OpenSubgroup G)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G ((f ≫ g).1 x))
    (hT : T.toSubgroup ≤ MulAction.stabilizer G (g.1 (f.1 x)))
    (hSigmaS : S.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (hSigmaT : T.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure) :
    Multiplicative.ofAdd (towerNormQuotientProjection G A f g
      (Multiplicative.toAdd (rfg ε))) = rg η := by
  have hST : S.toSubgroup ≤ T.toSubgroup := by
    rw [hSigmaS, hSigmaT]
    exact auxiliarySubgroup_le G d hd f x σ
  let q := auxiliaryCosetMap G S T hST
  have hq : q ≫ quotientPointMor G T T.isOpen (g.1 (f.1 x)) hT =
      quotientPointMor G S S.isOpen ((f ≫ g).1 x) hS := by
    have hfactor := auxiliaryCosetMap_point_factor G S T hST
      (g.1 (f.1 x)) hT
    convert hfactor using 1
  obtain ⟨V, hZint, _, _, hV⟩ := hv
  have hone : (1 : ZHatModel) ∈ V := by simpa using hZint 1
  have hmem : (1 : ZHatModel) ∈
      AddSubgroup.map (ιZ (quotObj G S S.isOpen)
        (quotient_connected G S)).toAddMonoidHom
        (v.app (quotObj G S S.isOpen)).range := by
    rw [hV (quotObj G S S.isOpen) (quotient_connected G S)]
    exact hone
  obtain ⟨b, ⟨π, rfl⟩, hπ⟩ := hmem
  have hπpush : ιZ (quotObj G T T.isOpen) (quotient_connected G T)
      (v.app (quotObj G T T.isOpen) (A.push q π)) = 1 := by
    have hval := (hZ (quotObj G S S.isOpen) (quotObj G T T.isOpen)
      (quotient_connected G S) (quotient_connected G T) q
      (QuotientGroup.mk (1 : G))).2
      (v.app (quotObj G S S.isOpen) π)
    have hnat := DFunLike.congr_fun (v.natural_push q) π
    change (v.app (quotObj G T T.isOpen)) ((A.push q) π) =
      (Zmod.push q) ((v.app (quotObj G S S.isOpen)) π) at hnat
    rw [← hnat] at hval
    rw [auxiliaryCosetMap_inertiaDeg_one G d hd hd_cont f x σ S T
      hSigmaS hSigmaT hST, one_nsmul] at hval
    exact hval.trans hπ
  exact specifiedReciprocity_projection_value G d hd Zmod ιZ A v f g
    rfg rg hrfg hrg x ε η σ hσ hε hη hdeg S T hS hT
    hSigmaS hSigmaT q hq π hπ hπpush

/-- A Galois tower projection square for deck transformations linked by the
same action on an intermediate point. -/
theorem specifiedReciprocity_projection_compatibility_of_deck
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g))
    (rfg : ↥(deck G (f ≫ g)) →*
      Multiplicative (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (rg : ↥(deck G g) →*
      Multiplicative (A.obj Z ⧸ (A.push g).range))
    (hrfg : IsReciprocity G d hd Zmod ιZ A v (f ≫ g) rfg)
    (hrg : IsReciprocity G d hd Zmod ιZ A v g rg)
    (x : X.carrier) (ε : ↥(deck G (f ≫ g)))
    (η : ↥(deck G g))
    (hη : η.1 (f.1 x) = f.1 (ε.1 x)) :
    Multiplicative.ofAdd (towerNormQuotientProjection G A f g
      (Multiplicative.toAdd (rfg ε))) = rg η := by
  obtain ⟨σ, hσ, hε, ⟨n, hn, hdeg⟩⟩ :=
    NT0317Open.positive_deck_lift G d hd hd_surj (f ≫ g) hfg x ε
  have hησ : η.1 (f.1 x) = σ • (f.1 x) := by
    rw [hη, hε, f.2]
  have hSopen : IsOpen
      (((Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure :
        Subgroup G) : Set G) :=
    NT0317Open.auxiliary_isOpen G d hd hd_cont hd_surj (f ≫ g)
      x σ hσ n hn hdeg
  let S : OpenSubgroup G :=
    ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure, hSopen⟩
  have hTopen : IsOpen
      (((Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure :
        Subgroup G) : Set G) :=
    Subgroup.isOpen_mono (auxiliarySubgroup_le G d hd f x σ) hSopen
  let T : OpenSubgroup G :=
    ⟨(Subgroup.zpowers σ ⊔ inertiaSub G d hd (f.1 x)).topologicalClosure,
      hTopen⟩
  have hS : S.toSubgroup ≤ MulAction.stabilizer G ((f ≫ g).1 x) := by
    apply Subgroup.topologicalClosure_minimal
    · refine sup_le ?_ ?_
      · exact Subgroup.zpowers_le.mpr hσ
      · exact inf_le_right.trans (stabilizer_le_map G (f ≫ g) x)
    · exact (⟨MulAction.stabilizer G ((f ≫ g).1 x),
        Z.cont ((f ≫ g).1 x)⟩ : OpenSubgroup G).isClosed
  have hT : T.toSubgroup ≤ MulAction.stabilizer G (g.1 (f.1 x)) := by
    apply Subgroup.topologicalClosure_minimal
    · refine sup_le ?_ ?_
      · exact Subgroup.zpowers_le.mpr hσ
      · exact inf_le_right.trans (stabilizer_le_map G g (f.1 x))
    · exact (⟨MulAction.stabilizer G (g.1 (f.1 x)),
        Z.cont (g.1 (f.1 x))⟩ : OpenSubgroup G).isClosed
  exact specifiedReciprocity_projection_compatibility G d hd hd_cont
    Zmod ιZ hZ A v hv f g rfg rg hrfg hrg x ε η σ hσ hε hησ
    ⟨n, hn, hdeg⟩ S T hS hT rfl rfl

/-- The supplied Exercise 19 family respects projection on linked deck
transformations of a Galois tower. -/
theorem reciprocityFamily_projection_compatibility_of_deck
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (x : X.carrier) (ε : ↥(deck G (f ≫ g)))
    (η : ↥(deck G g))
    (hη : η.1 (f.1 x) = f.1 (ε.1 x)) :
    Multiplicative.ofAdd (towerNormQuotientProjection G A f g
      (Multiplicative.toAdd
        (r X Z (f ≫ g) hfg (Abelianization.of ε)))) =
      r Y Z g hg (Abelianization.of η) := by
  exact specifiedReciprocity_projection_compatibility_of_deck G d hd
    hd_cont hd_surj Zmod ιZ hZ A v hv f g hfg
    ((r X Z (f ≫ g) hfg).comp Abelianization.of)
    ((r Y Z g hg).comp Abelianization.of)
    (hr X Z (f ≫ g) hfg) (hr Y Z g hg) x ε η hη

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19








end NT0318Inline20

/- Inlined, preserving attribution, from .workspace/tmp/NT0318GenericProjectionSquare.lean. -/
section NT0318Inline21

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The right reciprocity square for every Galois tower is forced by the
specified prime-element formula. -/
theorem reciprocityFamily_generic_projection_square
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (x : X.carrier) (ε : ↥(deck G (f ≫ g))) :
    Multiplicative.ofAdd (towerNormQuotientProjection G A f g
      (Multiplicative.toAdd
        (r X Z (f ≫ g) hfg (Abelianization.of ε)))) =
      r Y Z g hg (Abelianization.of
        (deckTowerProjection G f g hfg hg ε)) := by
  apply reciprocityFamily_projection_compatibility_of_deck G d hd
    hd_cont hd_surj Zmod ιZ hZ A v hv r hr f g hfg hg x ε
  exact deckTowerProjection_apply G f g hfg hg ε x

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline21

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicActualDiagram.lean. -/
section NT0318Inline22

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The actual cyclic tower diagram, with both reciprocity squares derived from
the supplied prime-element formula. -/
theorem cyclic_tower_actual_bijective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    [IsCyclic ↥(deck G (f ≫ g))]
    (hleft : Function.Bijective (r X Y f hf))
    (hright : Function.Bijective (r Y Z g hg)) :
    Function.Bijective (r X Z (f ≫ g) hfg) := by
  obtain ⟨hcycf, hcycg⟩ := cyclic_deck_tower G f g hfg hg
  letI : IsCyclic ↥(deck G f) := hcycf
  letI : IsCyclic ↥(deck G g) := hcycg
  obtain ⟨σf, hσf⟩ := finiteCyclicDeck_generator G f
  obtain ⟨σg, hσg⟩ := finiteCyclicDeck_generator G g
  obtain ⟨σfg, hσfg⟩ := finiteCyclicDeck_generator G (f ≫ g)
  let x : X.carrier := Classical.choice hfg.1.1
  let iB := (Abelianization.map (deckTowerIncl G f g)).toAdditive
  let pB := (Abelianization.map (deckTowerProjection G f g hfg hg)).toAdditive
  have hrow := cyclic_deck_abelian_row G f g hfg hg
  have hsquare₁ : (r X Z (f ≫ g) hfg).toAdditiveLeft.comp iB =
      (towerNormQuotientPush G A f g).comp (r X Y f hf).toAdditiveLeft := by
    ext ε
    change Multiplicative.toAdd
        (r X Z (f ≫ g) hfg
          (Abelianization.of (deckTowerIncl G f g ε))) =
      towerNormQuotientPush G A f g
        (Multiplicative.toAdd
          (r X Y f hf (Abelianization.of ε)))
    exact congrArg Multiplicative.toAdd
      (reciprocityFamily_tower_compatibility G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr f g hf hfg x ε).symm
  have hsquare₂ : (r Y Z g hg).toAdditiveLeft.comp pB =
      (towerNormQuotientProjection G A f g).comp
        (r X Z (f ≫ g) hfg).toAdditiveLeft := by
    ext ε
    change Multiplicative.toAdd
        (r Y Z g hg
          (Abelianization.of (deckTowerProjection G f g hfg hg ε))) =
      towerNormQuotientProjection G A f g
        (Multiplicative.toAdd
          (r X Z (f ≫ g) hfg (Abelianization.of ε)))
    exact congrArg Multiplicative.toAdd
      (reciprocityFamily_generic_projection_square G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr f g hfg hg x ε).symm
  exact cyclic_tower_reciprocity_bijective G A h19 f g hf hg hfg
    σf hσf σg hσg σfg hσfg x iB pB
    (r X Y f hf).toAdditiveLeft
    (r X Z (f ≫ g) hfg).toAdditiveLeft
    (r Y Z g hg).toAdditiveLeft
    hrow.1 hrow.2 hleft hright hsquare₁ hsquare₂

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline22

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicPrimeSubgroup.lean. -/
section NT0318Inline23

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Every nontrivial finite deck group contains an element of prime order. -/
theorem deck_exists_prime_order_of_nontrivial
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hdegree : Nat.card {a : X.carrier // f.1 a = f.1 x} ≠ 1) :
    ∃ p : ℕ, Nat.Prime p ∧
      ∃ ε : ↥(deck G f), orderOf ε = p := by
  have hcard : Nat.card ↥(deck G f) ≠ 1 := by
    rw [deck_card_eq_fiber_card G f hf x]
    exact hdegree
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ε, hε⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  exact ⟨p, hp, ε, hε⟩

theorem deck_subgroup_card_lt_of_ne_top
    {X Y : BSet G} (f : X ⟶ Y)
    (D : Subgroup ↥(deck G f)) (hD : D ≠ ⊤) :
    Nat.card D < Nat.card ↥(deck G f) := by
  have hle := Subgroup.card_le_card_group D
  exact lt_of_le_of_ne hle (by
    intro heq
    exact hD ((Subgroup.card_eq_iff_eq_top D).1 heq))

theorem deck_subgroup_one_lt_card_of_ne_bot
    {X Y : BSet G} (f : X ⟶ Y)
    (D : Subgroup ↥(deck G f)) (hD : D ≠ ⊥) :
    1 < Nat.card D :=
  (Subgroup.one_lt_card_iff_ne_bot D).2 hD

/-- A finite group of composite order has a proper nontrivial subgroup
generated by an element of prime order. -/
theorem deck_exists_proper_prime_subgroup
    {X Y : BSet G} (f : X ⟶ Y)
    (hdegree : Nat.card ↥(deck G f) ≠ 1)
    (hcomposite : ¬ Nat.Prime (Nat.card ↥(deck G f))) :
    ∃ D : Subgroup ↥(deck G f), D ≠ ⊥ ∧ D ≠ ⊤ := by
  let n := Nat.card ↥(deck G f)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hdegree
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ε, hε⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  let D := Subgroup.zpowers ε
  have hDcard : Nat.card D = p := by
    simpa [D] using (Nat.card_zpowers ε).trans hε
  have hDtop : D ≠ ⊤ := by
    intro htop
    have hpn : p = n := by
      calc
        p = Nat.card D := hDcard.symm
        _ = n := by simp [htop, n]
    have hnprime : Nat.Prime n := hpn.symm ▸ hp
    exact hcomposite hnprime
  have hDbot : D ≠ ⊥ := by
    intro hbot
    have hp1 : p = 1 := by
      calc
        p = Nat.card D := hDcard.symm
        _ = 1 := by simp [hbot]
    exact hp.ne_one hp1
  exact ⟨D, hDbot, hDtop⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19





end NT0318Inline23

/- Inlined, preserving attribution, from .workspace/tmp/NT0318IntermediateCover.lean. -/
section NT0318Inline24

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A connected pointed finite G-set maps to the cosets of any open subgroup
containing the point stabilizer. -/
noncomputable def intermediatePointMor {X : BSet G} (hX : IsConn G X)
    (x : X.carrier) (K : Subgroup G)
    (hK : MulAction.stabilizer G x ≤ K)
    (hOpen : IsOpen (K : Set G)) : X ⟶ quotObj G K hOpen := by
  classical
  let rep (a : X.carrier) : G := Classical.choose (hX.2 x a)
  have hrep (a : X.carrier) : rep a • x = a :=
    Classical.choose_spec (hX.2 x a)
  have hwell (a : X.carrier) (g : G) (hg : g • x = a) :
      QuotientGroup.mk (rep a) = (QuotientGroup.mk g : G ⧸ K) := by
    apply QuotientGroup.eq.mpr
    apply hK
    change ((rep a)⁻¹ * g) • x = x
    calc
      ((rep a)⁻¹ * g) • x = (rep a)⁻¹ • (g • x) := mul_smul _ _ _
      _ = (rep a)⁻¹ • (rep a • x) := congrArg _ (hg.trans (hrep a).symm)
      _ = x := inv_smul_smul _ _
  refine ⟨fun a => QuotientGroup.mk (rep a), ?_⟩
  intro g a
  change QuotientGroup.mk (rep (g • a)) = g • (QuotientGroup.mk (rep a) : G ⧸ K)
  rw [MulAction.Quotient.smul_mk]
  change QuotientGroup.mk (rep (g • a)) = QuotientGroup.mk (g * rep a)
  apply hwell
  rw [mul_smul, hrep]

/-- The intermediate map factors the original pointed map through `G/K`. -/
theorem intermediatePointMor_factor {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (K : Subgroup G) (hKx : MulAction.stabilizer G x ≤ K)
    (hKy : K ≤ MulAction.stabilizer G (f.1 x))
    (hOpen : IsOpen (K : Set G)) :
    intermediatePointMor G hX x K hKx hOpen ≫
      quotientPointMor G K hOpen (f.1 x) hKy = f := by
  apply Subtype.ext
  funext a
  obtain ⟨g, rfl⟩ := hX.2 x a
  change (Classical.choose (hX.2 x (g • x))) • f.1 x = f.1 (g • x)
  have hg := Classical.choose_spec (hX.2 x (g • x))
  calc
    (Classical.choose (hX.2 x (g • x))) • f.1 x =
        f.1 ((Classical.choose (hX.2 x (g • x))) • x) := (f.2 _ _).symm
    _ = f.1 (g • x) := congrArg f.1 hg

/-- The quotient cover is Galois when the base point stabilizer normalizes
the intermediate subgroup. -/
theorem quotientPointMor_isGalois_of_normalizer
    (K : Subgroup G) (hOpen : IsOpen (K : Set G))
    {Y : BSet G} (hY : IsConn G Y) (y : Y.carrier)
    (hKy : K ≤ MulAction.stabilizer G y)
    (hnormal : MulAction.stabilizer G y ≤ Subgroup.normalizer K) :
    IsGaloisMap G (quotientPointMor G K hOpen y hKy) := by
  refine ⟨⟨⟨QuotientGroup.mk (1 : G)⟩, ?_⟩, hY, ?_⟩
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        refine ⟨h * g⁻¹, ?_⟩
        change QuotientGroup.mk ((h * g⁻¹) * g) = QuotientGroup.mk h
        simp
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h =>
        have heq : g • y = h • y := by
          simpa [quotientPointMor, quotientPointMap_mk] using hab
        let t : G := g⁻¹ * h
        have ht : t ∈ MulAction.stabilizer G y := by
          change t • y = y
          dsimp [t]
          rw [mul_smul, ← heq]
          exact inv_smul_smul g y
        let e : Equiv.Perm (G ⧸ K) :=
          MulAction.toPermHom (↥((Subgroup.normalizer K).op)) (G ⧸ K)
            ⟨MulOpposite.op t, by change t ∈ Subgroup.normalizer K; exact hnormal ht⟩
        refine ⟨e, ⟨?_, ?_⟩, ?_⟩
        · intro σ q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change QuotientGroup.mk ((σ * k) * t) = QuotientGroup.mk (σ * (k * t))
            rw [mul_assoc]
        · intro q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change (k * t) • y = k • y
            rw [mul_smul, show t • y = y from ht]
        · change QuotientGroup.mk (g * t) = QuotientGroup.mk h
          dsimp [t]
          simp

/-- Every open-subgroup coset object is connected. -/
theorem quotientConnected (K : Subgroup G) (hOpen : IsOpen (K : Set G)) :
    IsConn G (quotObj G K hOpen) := by
  refine ⟨⟨QuotientGroup.mk (1 : G)⟩, ?_⟩
  intro a b
  induction a using QuotientGroup.induction_on with
  | _ g =>
    induction b using QuotientGroup.induction_on with
    | _ h =>
      refine ⟨h * g⁻¹, ?_⟩
      change QuotientGroup.mk ((h * g⁻¹) * g) = QuotientGroup.mk h
      simp

private theorem stabilizerQuotientOne (K : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K) = K := by
  ext σ
  change σ • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G) ↔ σ ∈ K
  simp [QuotientGroup.eq]

/-- The lower arrow of a subgroup tower `H ≤ K` is Galois if `H` is
normalized by `K`. The cover is an actual morphism in `B(G)`. -/
theorem quotientIntermediate_first_isGalois
    (H K : Subgroup G) (hOpen : IsOpen (H : Set G))
    (hHK : H ≤ K) (hNormal : K ≤ Subgroup.normalizer H) :
    IsGaloisMap G
      (quotientPointMor G H hOpen
        (X := quotObj G K (Subgroup.isOpen_mono hHK hOpen))
        (QuotientGroup.mk (1 : G))
        (by
          change H ≤ MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K)
          rw [stabilizerQuotientOne G K]
          exact hHK)) := by
  let hKopen := Subgroup.isOpen_mono hHK hOpen
  apply quotientPointMor_isGalois_of_normalizer G H hOpen
    (quotientConnected G K hKopen)
  change MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K) ≤
    Subgroup.normalizer H
  rw [stabilizerQuotientOne G K]
  exact hNormal

/-- The two quotient covers compose to the original pointed quotient cover. -/
theorem quotientIntermediate_factor
    (H K : Subgroup G) (hOpen : IsOpen (H : Set G))
    (hHK : H ≤ K) {Y : BSet G} (y : Y.carrier)
    (hKy : K ≤ MulAction.stabilizer G y) :
    quotientPointMor G H hOpen
        (X := quotObj G K (Subgroup.isOpen_mono hHK hOpen))
        (QuotientGroup.mk (1 : G))
        (by
          change H ≤ MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K)
          rw [stabilizerQuotientOne G K]
          exact hHK) ≫
      quotientPointMor G K (Subgroup.isOpen_mono hHK hOpen) y hKy =
      quotientPointMor G H hOpen y (hHK.trans hKy) := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change quotientPointMap G K y hKy
      (quotientPointMap G H
        (X := quotObj G K (Subgroup.isOpen_mono hHK hOpen))
        (QuotientGroup.mk (1 : G))
        (by
          change H ≤ MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K)
          rw [stabilizerQuotientOne G K]
          exact hHK)
        (QuotientGroup.mk g)) = g • y
    change quotientPointMap G K y hKy
      (g • (QuotientGroup.mk (1 : G) : G ⧸ K)) = g • y
    rw [show g • (QuotientGroup.mk (1 : G) : G ⧸ K) =
      QuotientGroup.mk g by simp]
    exact quotientPointMap_mk G K y hKy g

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19






end NT0318Inline24

/- Inlined, preserving attribution, from solutions/Neukirch_ANT_IV_6_Ex8.lean. -/
section NT0318Inline25
/- @problem
id:          NT-0321
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex8.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/331
upstream:
reviewed_by:
defects:
-/


namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 8 — f Galois ⟺ π₁(X,x) ⊴ π₁(Y,y); G(X|Y) ≅ π₁(Y,y)/π₁(X,x) ═══════════════ -/

namespace IV_6_ex8

variable (G : Type u) [Group G] (X Y : Type v) [MulAction G X] [MulAction G Y]

/-- `G(X|Y) = Aut_Y(X)`: the group of `G`-equivariant automorphisms of `X`
over `Y` (bijections `e : X ≃ X` commuting with the `G`-action and satisfying
`f ∘ e = f`), as a subgroup of `Equiv.Perm X`.  This is the bracketed
definition folded into the exercise. -/
def deck (f : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {e : Equiv.Perm X |
    (∀ (σ : G) (a : X), e (σ • a) = σ • e a) ∧ ∀ a : X, f (e a) = f a}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {e₁ e₂} h₁ h₂ => ⟨fun σ a => by
      simp only [Equiv.Perm.mul_apply, h₂.1, h₁.1], fun a => by
      simp only [Equiv.Perm.mul_apply, h₂.2, h₁.2]⟩
  inv_mem' := fun {e} h => by
    refine ⟨fun σ a => e.injective ?_, fun a => ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h.1, Equiv.apply_symm_apply]
    · have hthis := h.2 (e⁻¹ a)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hthis
      rw [Equiv.Perm.inv_def]
      exact hthis.symm

/-- `f` is **Galois** (bracketed definition folded into the exercise): the
group `G(X|Y) = Aut_Y(X)` operates transitively on the fibres `f⁻¹(y)`.
(The bracketed definition also requires `X`, `Y` connected; connectivity is
carried as an explicit hypothesis of `statement_a`/`statement_b` below.) -/
def IsGaloisMap (f : X → Y) : Prop :=
  ∀ a b : X, f a = f b → ∃ e ∈ deck G X Y f, e a = b

private noncomputable def cosetRight (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) : G ⧸ H → G ⧸ H :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ H))
    (by
    intro a b hab
    have habH : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have habK : a⁻¹ * b ∈ K := hHK habH
    have hq : (⟨a⁻¹ * b, habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem (⟨a⁻¹ * b, habK⟩ : K) hq (⟨t, ht⟩ : K)
    have hcH : t * (a⁻¹ * b) * t⁻¹ ∈ H := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    have heq : (a * t⁻¹)⁻¹ * (b * t⁻¹) = t * (a⁻¹ * b) * t⁻¹ := by group
    apply QuotientGroup.eq.mpr
    rw [heq]
    exact hcH)

private theorem cosetRight_mk (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) :
    cosetRight G H K hHK t ht (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) := by
  rfl

private theorem cosetRight_smul (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) (q : G ⧸ H) :
    cosetRight G H K hHK t ht (g • q) = g • cosetRight G H K hHK t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_comp_inv (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) :
    Function.Bijective (cosetRight G H K hHK t ht) := by
  constructor
  · intro q q' h
    revert h
    refine Quotient.inductionOn₂' q q' ?_
    intro a b hab
    have h' : (QuotientGroup.mk (a * t⁻¹) : G ⧸ H) = QuotientGroup.mk (b * t⁻¹) := by
      simpa only [cosetRight_mk] using hab
    have habH : (a * t⁻¹)⁻¹ * (b * t⁻¹) ∈ H := QuotientGroup.eq.mp h'
    have habK : (a * t⁻¹)⁻¹ * (b * t⁻¹) ∈ K := hHK habH
    have hq : (⟨(a * t⁻¹)⁻¹ * (b * t⁻¹), habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem
      (⟨(a * t⁻¹)⁻¹ * (b * t⁻¹), habK⟩ : K) hq (⟨t⁻¹, K.inv_mem ht⟩ : K)
    apply QuotientGroup.eq.mpr
    have heq : t⁻¹ * ((a * t⁻¹)⁻¹ * (b * t⁻¹)) * t = a⁻¹ * b := by group
    rw [← heq]
    have hcH : t⁻¹ * ((a * t⁻¹)⁻¹ * (b * t⁻¹)) * t ∈ H :=
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    exact hcH
  · intro q
    refine Quotient.inductionOn' q ?_
    intro a
    refine ⟨QuotientGroup.mk (a * t), ?_⟩
    change QuotientGroup.mk ((a * t) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group

private noncomputable def quotientOrbitEquiv (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) : G ⧸ MulAction.stabilizer G x ≃ α :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x) ⟨
    MulAction.injective_ofQuotientStabilizer G x,
    fun y => let ⟨g, hg⟩ := htrans x y; ⟨QuotientGroup.mk g, by simpa using hg⟩⟩

private theorem quotientOrbitEquiv_smul (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) (g : G) (q : G ⧸ MulAction.stabilizer G x) :
    quotientOrbitEquiv G α x htrans (g • q) = g • quotientOrbitEquiv G α x htrans q :=
  MulAction.ofQuotientStabilizer_smul G x g q

private noncomputable def deckOfStabilizer (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) : ↥(deck G X Y f) := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  let E := quotientOrbitEquiv G X x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_comp_inv G H K hHK t ht)
  let e : Equiv.Perm X := E.symm.trans (R.trans E)
  refine ⟨e, ?_⟩
  constructor
  · intro g a
    change E (R (E.symm (g • a))) = g • E (R (E.symm a))
    have hE (q : G ⧸ H) : E (g • q) = g • E q := by
      simpa [E] using quotientOrbitEquiv_smul G X x htransX g q
    rw [← hE]
    apply congrArg E
    have hsymm : E.symm (g • a) = g • E.symm a := by
      apply E.injective
      calc
        E (E.symm (g • a)) = g • a := E.apply_symm_apply _
        _ = g • E (E.symm a) := by rw [E.apply_symm_apply]
        _ = E (g • E.symm a) := (hE (E.symm a)).symm
    rw [hsymm]
    exact cosetRight_smul G H K hHK t ht g (E.symm a)
  · intro a
    obtain ⟨g, rfl⟩ := htransX x a
    change f (E (R (E.symm (g • x)))) = f (g • x)
    have hs : E.symm (g • x) = QuotientGroup.mk g := by
      apply E.injective
      simp [E, quotientOrbitEquiv]
    rw [hs]
    change f (E (R (QuotientGroup.mk g))) = f (g • x)
    rw [show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
      simp [R, cosetRight_mk]]
    change f (MulAction.ofQuotientStabilizer G x
      (QuotientGroup.mk (g * t⁻¹) : G ⧸ MulAction.stabilizer G x)) = f (g • x)
    rw [MulAction.ofQuotientStabilizer_mk, hf, hf, mul_smul]
    have htfix : t • f x = f x := MulAction.mem_stabilizer_iff.mp ht
    have htinverse : t⁻¹ • f x = f x := by
      calc
        t⁻¹ • f x = t⁻¹ • (t • f x) := by rw [htfix]
        _ = f x := by simp
    rw [htinverse]

private theorem deckOfStabilizer_apply_smul (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) (g : G) :
    (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 (g • x) = (g * t⁻¹) • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  let E := quotientOrbitEquiv G X x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_comp_inv G H K hHK t ht)
  have hs : E.symm (g • x) = QuotientGroup.mk g := by
    apply E.injective
    simp [E, quotientOrbitEquiv]
  change E (R (E.symm (g • x))) = (g * t⁻¹) • x
  rw [hs, show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
    simp [R, cosetRight_mk]]
  exact MulAction.ofQuotientStabilizer_mk G x (g * t⁻¹)

@[simp] private theorem deckOfStabilizer_apply_base (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) :
    (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 x = t⁻¹ • x := by
  simpa using deckOfStabilizer_apply_smul G X Y htransX f hf x hHK t ht 1

/-- **Neukirch IV.§6, Exercise 8, first claim** (book p. 307).

"[If `X` is a finite `G`-set and `x ∈ X`, then
`π₁(X, x) = G_x = {σ ∈ G | σx = x}` is called the *fundamental group* of `X`
with base point `x`.  For a map `f : X → Y` in `B(G)`, one puts
`G(X|Y) = Aut_Y(X)`; `f` is called *Galois* if `X` and `Y` are connected and
`G(X|Y)` operates transitively on the fibres `f⁻¹(y)`.]
Let `f : X → Y` be a map of connected finite `G`-sets, and let `x ∈ X`,
`y = f(x) ∈ Y`.  Show that `f` is Galois if and only if `π₁(X, x)` is a
normal subgroup of `π₁(Y, y)`."

Here `π₁(X,x) = MulAction.stabilizer G x`, viewed inside
`π₁(Y,y) = MulAction.stabilizer G (f x)` via `subgroupOf` (note
`G_x ≤ G_{f x}` automatically, by equivariance of `f`). -/
theorem statement_a
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) :
    IsGaloisMap G X Y f ↔
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  have hHK : H ≤ K := by
    intro g hg
    change g • x = x at hg
    change g • f x = f x
    rw [← hf, hg]
  constructor
  · intro hGal
    constructor
    intro n hn k
    change k * n * k⁻¹ ∈ H.subgroupOf K
    have hnG : (n : G) ∈ H := hn
    have hkG : (k : G) ∈ K := k.2
    have hkfix : (k : G) • f x = f x := MulAction.mem_stabilizer_iff.mp hkG
    have hfiber : f x = f ((k : G)⁻¹ • x) := by
      rw [hf, (inv_smul_eq_iff).2 hkfix.symm]
    obtain ⟨e, he, hex⟩ := hGal x ((k : G)⁻¹ • x) hfiber
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hnG
    have hcomm := he.1 (n : G) x
    rw [hnfix, hex] at hcomm
    have hconj : ((k : G) * (n : G) * (k : G)⁻¹) • x = x := by
      have hh := congrArg (fun z => (k : G) • z) hcomm
      simpa [smul_smul, mul_assoc] using hh.symm
    exact MulAction.mem_stabilizer_iff.mpr hconj
  · intro hnormal
    letI : (H.subgroupOf K).Normal := hnormal
    intro a b hab
    obtain ⟨g, hg⟩ := htransX x a
    obtain ⟨h, hh⟩ := htransX x b
    have hga : f (g • x) = g • f x := hf g x
    have hha : f (h • x) = h • f x := hf h x
    have hpoints : g • f x = h • f x := by
      calc
        g • f x = f (g • x) := hga.symm
        _ = f a := by rw [hg]
        _ = f b := hab
        _ = f (h • x) := by rw [hh]
        _ = h • f x := hha
    let t := h⁻¹ * g
    have htfix : t • f x = f x := by
      dsimp [t]
      rw [mul_smul]
      calc
        h⁻¹ • (g • f x) = h⁻¹ • (h • f x) := congrArg (fun z => h⁻¹ • z) hpoints
        _ = f x := by simp
    have ht : t ∈ K := MulAction.mem_stabilizer_iff.mpr htfix
    have he : (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 a = b := by
      rw [← hg, ← hh, deckOfStabilizer_apply_smul G X Y htransX f hf x hHK t ht g]
      change (g * t⁻¹) • x = h • x
      simp [t, mul_assoc]
    exact ⟨deckOfStabilizer G X Y htransX f hf x hHK t ht,
      (deckOfStabilizer G X Y htransX f hf x hHK t ht).2, he⟩

/-- **Neukirch IV.§6, Exercise 8, second claim** (book p. 307).

"In this case, one has a canonical isomorphism
`G(X|Y) ≅ π₁(Y, y)/π₁(X, x)`."

The normality (equivalent to Galois by `statement_a`) is carried as an
instance so that the quotient group exists.  The isomorphism is pinned to be
the canonical one: the class of `σ ∈ π₁(Y,y)` maps to the unique deck
transformation sending the base point `x` to `σ⁻¹ • x` (the inverse makes
`σ ↦ e_σ` a homomorphism). -/
theorem statement_b
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) (hGal : IsGaloisMap G X Y f)
    [((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal] :
    ∃ φ : (↥(MulAction.stabilizer G (f x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))) ≃*
        ↥(deck G X Y f),
      ∀ σ : ↥(MulAction.stabilizer G (f x)),
        ((φ (QuotientGroup.mk σ) : ↥(deck G X Y f)) : Equiv.Perm X) x = (σ : G)⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  have hHK : H ≤ K := by
    intro g hg
    change g • x = x at hg
    change g • f x = f x
    rw [← hf, hg]
  let N := H.subgroupOf K
  letI : N.Normal := inferInstance
  have dext (d₁ d₂ : ↥(deck G X Y f))
      (hx : (d₁ : Equiv.Perm X) x = (d₂ : Equiv.Perm X) x) : d₁ = d₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨g, rfl⟩ := htransX x a
    calc
      (d₁ : Equiv.Perm X) (g • x) = g • (d₁ : Equiv.Perm X) x := d₁.2.1 g x
      _ = g • (d₂ : Equiv.Perm X) x := by rw [hx]
      _ = (d₂ : Equiv.Perm X) (g • x) := (d₂.2.1 g x).symm
  let ψ : K →* ↥(deck G X Y f) := {
    toFun := fun t => deckOfStabilizer G X Y htransX f hf x hHK t.1 t.2
    map_one' := by
      apply dext (deckOfStabilizer G X Y htransX f hf x hHK 1 (show (1 : G) ∈ K by simp)) 1
      simpa using deckOfStabilizer_apply_base G X Y htransX f hf x hHK 1
        (show (1 : G) ∈ K by simp)
    map_mul' := by
      intro a b
      apply dext
        (deckOfStabilizer G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2))
        (deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2 *
          deckOfStabilizer G X Y htransX f hf x hHK b.1 b.2)
      have hl := deckOfStabilizer_apply_base G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2)
      change ((deckOfStabilizer G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2) : Equiv.Perm X) x) = _
      rw [hl]
      change (a.1 * b.1)⁻¹ • x =
        (deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2 : Equiv.Perm X)
          ((deckOfStabilizer G X Y htransX f hf x hHK b.1 b.2 : Equiv.Perm X) x)
      rw [deckOfStabilizer_apply_base G X Y htransX f hf x hHK b.1 b.2]
      rw [(deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2).2.1 b.1⁻¹ x]
      rw [deckOfStabilizer_apply_base G X Y htransX f hf x hHK a.1 a.2]
      simp [mul_smul]
  }
  have hNker : N ≤ ψ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply dext (ψ n) 1
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hn
    change (deckOfStabilizer G X Y htransX f hf x hHK n.1 n.2 : Equiv.Perm X) x = x
    rw [deckOfStabilizer_apply_base]
    calc
      (n : G)⁻¹ • x = (n : G)⁻¹ • ((n : G) • x) := by rw [hnfix]
      _ = x := by simp
  let φ0 : (K ⧸ N) →* ↥(deck G X Y f) := QuotientGroup.lift N ψ hNker
  have hsurj : Function.Surjective φ0 := by
    intro d
    obtain ⟨g, hg⟩ := htransX x ((d : Equiv.Perm X) x)
    have hgK : g ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      calc
        g • f x = f (g • x) := (hf g x).symm
        _ = f ((d : Equiv.Perm X) x) := by rw [hg]
        _ = f x := d.2.2 x
    refine ⟨QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩, ?_⟩
    apply dext (φ0 (QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩)) d
    change (deckOfStabilizer G X Y htransX f hf x hHK g⁻¹ (K.inv_mem hgK) : Equiv.Perm X) x =
      (d : Equiv.Perm X) x
    rw [deckOfStabilizer_apply_base]
    simpa [inv_inv] using hg
  have hinj : Function.Injective φ0 := by
    intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂' q₁ q₂ ?_
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hbase := congrArg (fun d : ↥(deck G X Y f) => (d : Equiv.Perm X) x) hab
    have hbase' : (ψ a : ↥(deck G X Y f)).1 x = (ψ b : ↥(deck G X Y f)).1 x := by
      simpa [φ0, QuotientGroup.lift_mk] using hbase
    have ha : ((ψ a : ↥(deck G X Y f)) : Equiv.Perm X) x = (a : G)⁻¹ • x := by
      exact deckOfStabilizer_apply_base G X Y htransX f hf x hHK a.1 a.2
    have hb : ((ψ b : ↥(deck G X Y f)) : Equiv.Perm X) x = (b : G)⁻¹ • x := by
      exact deckOfStabilizer_apply_base G X Y htransX f hf x hHK b.1 b.2
    rw [ha, hb] at hbase'
    have hba : (b : G) * (a : G)⁻¹ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mp
      calc
        ((b : G) * (a : G)⁻¹) • x = (b : G) • ((a : G)⁻¹ • x) := by rw [mul_smul]
        _ = (b : G) • ((b : G)⁻¹ • x) := by rw [hbase']
        _ = x := by simp
    have hq : (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) ∈ N := hba
    have hconj := (show N.Normal from inferInstance).conj_mem
      (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) hq
      (⟨(a : G)⁻¹, K.inv_mem a.2⟩ : K)
    have hmemH : (a : G)⁻¹ * (b : G) ∈ H := by
      have hc := Subgroup.mem_subgroupOf.mp hconj
      change (a : G)⁻¹ * ((b : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ ∈ H at hc
      simpa [inv_inv, mul_assoc] using hc
    change ((a : K)⁻¹ * b) ∈ H.subgroupOf K
    exact hmemH
  let φ : (K ⧸ N) ≃* ↥(deck G X Y f) := MulEquiv.ofBijective φ0 ⟨hinj, hsurj⟩
  refine ⟨φ, ?_⟩
  intro σ
  simpa [φ, φ0, QuotientGroup.lift_mk, ψ] using
    deckOfStabilizer_apply_base G X Y htransX f hf x hHK σ.1 σ.2

end IV_6_ex8

end Sec6A

end NT0318Inline25

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaximalAbelianIntermediate.lean. -/
section NT0318Inline26

set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- In a Galois cover, the source-point stabilizer is normalized by the
base-point stabilizer. -/
theorem stabilizer_le_normalizer_of_galois
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (MulAction.stabilizer G x) := by
  have hconj (s : G) (hs : s ∈ MulAction.stabilizer G (f.1 x))
      (τ : G) (hτ : τ ∈ MulAction.stabilizer G x) :
      s⁻¹ * τ * s ∈ MulAction.stabilizer G x := by
    have hfx : f.1 (s • x) = f.1 x := by
      rw [f.2]
      exact MulAction.mem_stabilizer_iff.mp hs
    obtain ⟨ε, hε, heval⟩ := hf.2.2 x (s • x) hfx.symm
    have hτx : τ • x = x := MulAction.mem_stabilizer_iff.mp hτ
    have hεx : ε (τ • x) = τ • ε x := hε.1 τ x
    have hfix : τ • (s • x) = s • x := by
      rw [← heval, ← hεx, hτx]
    change (s⁻¹ * τ * s) • x = x
    rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  intro σ hσ
  apply Subgroup.mem_normalizer_iff.mpr
  intro τ
  constructor
  · intro hτ
    convert hconj σ⁻¹ ((MulAction.stabilizer G (f.1 x)).inv_mem hσ) τ hτ using 1
    simp
  · intro hτ
    have h := hconj σ hσ (σ * τ * σ⁻¹) hτ
    convert h using 1
    group

/-- The pullback of the commutator subgroup of the deck group to the base
stabilizer, written inside the ambient group. -/
def maximalAbelianIntermediateSubgroup {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) : Subgroup G :=
  MulAction.stabilizer G x ⊔
    ⁅MulAction.stabilizer G (f.1 x), MulAction.stabilizer G (f.1 x)⁆

theorem maximalAbelianIntermediate_bounds {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ maximalAbelianIntermediateSubgroup G f x ∧
    maximalAbelianIntermediateSubgroup G f x ≤
      MulAction.stabilizer G (f.1 x) := by
  constructor
  · exact le_sup_left
  · exact sup_le (stabilizer_le_map G f x)
      (Subgroup.commutator_le_self _)

theorem maximalAbelianIntermediate_isOpen {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    IsOpen (maximalAbelianIntermediateSubgroup G f x : Set G) :=
  Subgroup.isOpen_mono (maximalAbelianIntermediate_bounds G f x).1 (X.cont x)

theorem maximalAbelianIntermediate_normalized {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (maximalAbelianIntermediateSubgroup G f x) := by
  let H := MulAction.stabilizer G x
  let T := MulAction.stabilizer G (f.1 x)
  have hHT : T ≤ Subgroup.normalizer H :=
    stabilizer_le_normalizer_of_galois G f hf x
  have hCT : T ≤ Subgroup.normalizer (⁅T, T⁆ : Subgroup G) := by
    have hC : (⁅T, T⁆ : Subgroup G).subgroupOf T = commutator T := by
      rw [← T.map_subtype_commutator]
      ext t
      constructor
      · rintro ⟨s, hs, heq⟩
        have hst : s = t := Subtype.ext heq
        simpa [hst] using hs
      · intro ht
        exact ⟨t, ht, rfl⟩
    have hnormal : (⁅T, T⁆ : Subgroup G).subgroupOf T |>.Normal :=
      hC.symm ▸ (inferInstance : (commutator T).Normal)
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer
      (Subgroup.commutator_le_self T)).mp hnormal
  simpa only [maximalAbelianIntermediateSubgroup] using
    (le_inf hHT hCT).trans
      (Subgroup.normalizer_inf_normalizer_le_normalizer_sup H ⁅T, T⁆)

theorem maximalAbelianIntermediate_quotient_commutative {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    ∀ a b : J ⧸ K.subgroupOf J, a * b = b * a := by
  dsimp
  let J := MulAction.stabilizer G (f.1 x)
  let K := maximalAbelianIntermediateSubgroup G f x
  have hKJ : K ≤ J := (maximalAbelianIntermediate_bounds G f x).2
  letI : (K.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  have hle : commutator J ≤ K.subgroupOf J := by
    intro j hj
    have hcomm : (commutator J).map J.subtype =
        ⁅J, J⁆ := J.map_subtype_commutator
    have hjmap : (j : G) ∈ ⁅J, J⁆ := by
      rw [← hcomm]
      exact ⟨j, hj, rfl⟩
    exact (le_sup_right : ⁅J, J⁆ ≤ MulAction.stabilizer G x ⊔ ⁅J, J⁆) hjmap
  haveI : Std.Commutative (fun a b : J ⧸ K.subgroupOf J => a * b) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hle
  intro a b
  exact ‹Std.Commutative (fun a b : J ⧸ K.subgroupOf J => a * b)›.comm a b

/-- The group quotient map on stabilizers underlying the deck projection. -/
noncomputable def maximalAbelianStabilizerProjection {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let H := MulAction.stabilizer G x
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (H.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (stabilizer_le_normalizer_of_galois G f hf x)
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    (J ⧸ H.subgroupOf J) →* (J ⧸ K.subgroupOf J) := by
  dsimp
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  exact QuotientGroup.quotientMapSubgroupOfOfLe
    (maximalAbelianIntermediate_bounds G f x).1 (le_refl _)

theorem maximalAbelianStabilizerProjection_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    Function.Surjective (maximalAbelianStabilizerProjection G f hf x) := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  intro q
  induction q using QuotientGroup.induction_on with
  | _ j =>
    refine ⟨QuotientGroup.mk j, ?_⟩
    simp [maximalAbelianStabilizerProjection]
    exact congrArg QuotientGroup.mk (Subtype.ext rfl)

theorem maximalAbelianStabilizerProjection_ker_mk {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (j : MulAction.stabilizer G (f.1 x)) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    maximalAbelianStabilizerProjection G f hf x (QuotientGroup.mk j) = 1 ↔
      (j : G) ∈ maximalAbelianIntermediateSubgroup G f x := by
  dsimp
  rw [show maximalAbelianStabilizerProjection G f hf x (QuotientGroup.mk j) =
      (QuotientGroup.mk j :
        (MulAction.stabilizer G (f.1 x)) ⧸
          (maximalAbelianIntermediateSubgroup G f x).subgroupOf
            (MulAction.stabilizer G (f.1 x))) by
    simp [maximalAbelianStabilizerProjection]
    exact congrArg QuotientGroup.mk (Subtype.ext rfl)]
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  exact QuotientGroup.eq_one_iff j

/-- The stabilizer quotient projection has precisely the derived subgroup as
its kernel. This is the algebraic maximal-abelian row before identifying
stabilizer quotients with deck groups. -/
theorem maximalAbelianStabilizerProjection_ker {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let H := MulAction.stabilizer G x
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (H.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (stabilizer_le_normalizer_of_galois G f hf x)
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    (maximalAbelianStabilizerProjection G f hf x).ker =
      commutator (J ⧸ H.subgroupOf J) := by
  dsimp
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  let K := maximalAbelianIntermediateSubgroup G f x
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : (K.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  let Q := J ⧸ H.subgroupOf J
  let π : J →* Q := QuotientGroup.mk' (H.subgroupOf J)
  have hCsub : (⁅J, J⁆ : Subgroup G).subgroupOf J = commutator J := by
    rw [← J.map_subtype_commutator]
    ext j
    constructor
    · rintro ⟨a, ha, hae⟩
      have hja : a = j := Subtype.ext hae
      simpa [hja] using ha
    · intro hj
      exact ⟨j, hj, rfl⟩
  have hKsub : K.subgroupOf J = H.subgroupOf J ⊔ commutator J := by
    change (H ⊔ ⁅J, J⁆).subgroupOf J = _
    rw [Subgroup.subgroupOf_sup (stabilizer_le_map G f x)
      (Subgroup.commutator_le_self J), hCsub]
  have hCmap : (commutator J).map π ≤ commutator Q := by
    rw [map_commutator_eq]
    exact (Subgroup.commutator_mono le_top le_top).trans_eq (by
      simp only [commutator_def])
  have hKpre : K.subgroupOf J ≤ (commutator Q).comap π := by
    rw [hKsub]
    apply sup_le
    · intro j hj
      change π j ∈ commutator Q
      have hjone : π j = 1 := (QuotientGroup.eq_one_iff j).2 hj
      rw [hjone]
      exact (commutator Q).one_mem
    · intro j hj
      exact hCmap ⟨j, hj, rfl⟩
  apply le_antisymm
  · intro q hq
    induction q using QuotientGroup.induction_on with
    | _ j =>
      have hj : j ∈ K.subgroupOf J :=
        (maximalAbelianStabilizerProjection_ker_mk G f hf x j).1 hq
      exact hKpre hj
  · rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (maximalAbelianIntermediate_quotient_commutative G f hf x _ _)

/-- Pointed deck identification from Neukirch IV.6 Exercise 8. The
representative `j` acts at the base point as `j⁻¹ • x`. -/
theorem pointedDeckQuotientEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let H := MulAction.stabilizer G x
    let J := MulAction.stabilizer G (f.1 x)
    letI : (H.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (stabilizer_le_normalizer_of_galois G f hf x)
    ∃ φ : (J ⧸ H.subgroupOf J) ≃* ↥(deck G f),
      ∀ j : J, (φ (QuotientGroup.mk j)).1 x = (j : G)⁻¹ • x := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  obtain ⟨φ, hφ⟩ := Sec6A.IV_6_ex8.statement_b G X.carrier Y.carrier
    X.cont Y.cont hf.1.2 hf.2.1.2 f.1 f.2 x hf.2.2
  exact ⟨φ, hφ⟩

noncomputable def pointedDeckEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let H := MulAction.stabilizer G x
    let J := MulAction.stabilizer G (f.1 x)
    letI : (H.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (stabilizer_le_normalizer_of_galois G f hf x)
    (J ⧸ H.subgroupOf J) ≃* ↥(deck G f) :=
  Classical.choose (pointedDeckQuotientEquiv G f hf x)

theorem pointedDeckEquiv_mk_apply {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (j : MulAction.stabilizer G (f.1 x)) :
    ((pointedDeckEquiv G f hf x (QuotientGroup.mk j)) : Equiv.Perm X.carrier) x =
      (j : G)⁻¹ • x :=
  (Classical.choose_spec (pointedDeckQuotientEquiv G f hf x)) j

noncomputable def actualDeckMaxAbelianProjection {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    ↥(deck G f) →* (J ⧸ K.subgroupOf J) := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  exact (maximalAbelianStabilizerProjection G f hf x).comp
    (pointedDeckEquiv G f hf x).symm.toMonoidHom

theorem actualDeckMaxAbelianProjection_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    Function.Surjective (actualDeckMaxAbelianProjection G f hf x) := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  exact (maximalAbelianStabilizerProjection_surjective G f hf x).comp
    (pointedDeckEquiv G f hf x).symm.surjective

theorem actualDeckMaxAbelianProjection_ker {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    (actualDeckMaxAbelianProjection G f hf x).ker =
      commutator ↥(deck G f) := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  let φ := pointedDeckEquiv G f hf x
  let q := maximalAbelianStabilizerProjection G f hf x
  have hker : q.ker = commutator _ :=
    maximalAbelianStabilizerProjection_ker G f hf x
  have hmap : (commutator _).map φ.toMonoidHom =
      commutator ↥(deck G f) := by
    rw [map_commutator_eq]
    have hrange : φ.toMonoidHom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr φ.surjective
    rw [hrange]
    simp only [commutator_def]
  calc
    (actualDeckMaxAbelianProjection G f hf x).ker =
        (q.comp φ.symm.toMonoidHom).ker := rfl
    _ = q.ker.map φ.toMonoidHom :=
      MonoidHom.ker_comp_mulEquiv q φ.symm
    _ = (commutator _).map φ.toMonoidHom := by rw [hker]
    _ = commutator ↥(deck G f) := hmap

/-- The canonical pointed cover through the maximal abelian intermediate. -/
noncomputable def maximalAbelianIntermediate {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) : BSet G :=
  quotObj G (maximalAbelianIntermediateSubgroup G f x)
    (maximalAbelianIntermediate_isOpen G f x)

noncomputable def maximalAbelianFirstMap {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    X ⟶ maximalAbelianIntermediate G f x :=
  intermediatePointMor G hf.1 x
    (maximalAbelianIntermediateSubgroup G f x)
    (maximalAbelianIntermediate_bounds G f x).1
    (maximalAbelianIntermediate_isOpen G f x)

noncomputable def maximalAbelianSecondMap {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    maximalAbelianIntermediate G f x ⟶ Y :=
  quotientPointMor G (maximalAbelianIntermediateSubgroup G f x)
    (maximalAbelianIntermediate_isOpen G f x) (f.1 x)
    (maximalAbelianIntermediate_bounds G f x).2

theorem maximalAbelianIntermediate_factor {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    maximalAbelianFirstMap G f hf x ≫
      maximalAbelianSecondMap G f x = f :=
  intermediatePointMor_factor G f hf.1 x
    (maximalAbelianIntermediateSubgroup G f x)
    (maximalAbelianIntermediate_bounds G f x).1
    (maximalAbelianIntermediate_bounds G f x).2
    (maximalAbelianIntermediate_isOpen G f x)

theorem maximalAbelianSecondMap_isGalois {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    IsGaloisMap G (maximalAbelianSecondMap G f x) :=
  quotientPointMor_isGalois_of_normalizer G
    (maximalAbelianIntermediateSubgroup G f x)
    (maximalAbelianIntermediate_isOpen G f x)
    hf.2.1 (f.1 x)
    (maximalAbelianIntermediate_bounds G f x).2
    (maximalAbelianIntermediate_normalized G f hf x)

theorem maximalAbelianIntermediate_base_stabilizer {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G
      (QuotientGroup.mk (1 : G) : (maximalAbelianIntermediate G f x).carrier) =
      maximalAbelianIntermediateSubgroup G f x := by
  ext σ
  change σ • (QuotientGroup.mk (1 : G) :
    G ⧸ maximalAbelianIntermediateSubgroup G f x) =
      QuotientGroup.mk (1 : G) ↔ _
  simp [QuotientGroup.eq]

/-- The pointed deck group of the maximal abelian intermediate is the
stabilizer quotient `J/K`. -/
theorem maximalAbelianSecondDeckEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    ∃ φ : (J ⧸ K.subgroupOf J) ≃*
      ↥(deck G (maximalAbelianSecondMap G f x)),
      ∀ j : J, (φ (QuotientGroup.mk j)).1
        (QuotientGroup.mk (1 : G) : (maximalAbelianIntermediate G f x).carrier) =
          (j : G)⁻¹ • (QuotientGroup.mk (1 : G) :
            (maximalAbelianIntermediate G f x).carrier) := by
  let M := maximalAbelianIntermediate G f x
  let g := maximalAbelianSecondMap G f x
  let m : M.carrier := QuotientGroup.mk (1 : G)
  have hm : MulAction.stabilizer G m =
      maximalAbelianIntermediateSubgroup G f x :=
    maximalAbelianIntermediate_base_stabilizer G f x
  have hgm : g.1 m = f.1 x := by
    change (1 : G) • f.1 x = f.1 x
    simp
  let hg := maximalAbelianSecondMap_isGalois G f hf x
  obtain ⟨φ, hφ⟩ := pointedDeckQuotientEquiv G g hg m
  have hJ : MulAction.stabilizer G (g.1 m) =
      MulAction.stabilizer G (f.1 x) := congrArg (MulAction.stabilizer G) hgm
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  letI : ((MulAction.stabilizer G m).subgroupOf
      (MulAction.stabilizer G (g.1 m))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G g hg m)
  let e := QuotientGroup.equivQuotientSubgroupOfOfEq hm.symm hJ.symm
  refine ⟨e.trans φ, ?_⟩
  intro j
  have hej : e (QuotientGroup.mk j) =
      QuotientGroup.mk ⟨j.1, hJ.symm ▸ j.2⟩ := by
    change QuotientGroup.mk (Subgroup.inclusion hJ.symm.le j) =
      QuotientGroup.mk ⟨j.1, hJ.symm ▸ j.2⟩
    exact congrArg QuotientGroup.mk (Subtype.ext rfl)
  change (φ (e (QuotientGroup.mk j))).1 m = (j : G)⁻¹ • m
  rw [hej, hφ]

noncomputable def pointedSecondDeckEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    let J := MulAction.stabilizer G (f.1 x)
    let K := maximalAbelianIntermediateSubgroup G f x
    letI : (K.subgroupOf J).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer
        (maximalAbelianIntermediate_normalized G f hf x)
    (J ⧸ K.subgroupOf J) ≃*
      ↥(deck G (maximalAbelianSecondMap G f x)) :=
  Classical.choose (maximalAbelianSecondDeckEquiv G f hf x)

theorem pointedSecondDeckEquiv_mk_apply {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (j : MulAction.stabilizer G (f.1 x)) :
    ((pointedSecondDeckEquiv G f hf x (QuotientGroup.mk j)) :
      Equiv.Perm (maximalAbelianIntermediate G f x).carrier)
        (QuotientGroup.mk (1 : G)) =
      (j : G)⁻¹ • (QuotientGroup.mk (1 : G) :
        (maximalAbelianIntermediate G f x).carrier) :=
  (Classical.choose_spec (maximalAbelianSecondDeckEquiv G f hf x)) j

/-- The actual map between the two deck groups in the maximal-abelian
intermediate tower. -/
noncomputable def maximalAbelianDeckProjection {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    ↥(deck G f) →* ↥(deck G (maximalAbelianSecondMap G f x)) := by
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  exact (pointedSecondDeckEquiv G f hf x).toMonoidHom.comp
    (actualDeckMaxAbelianProjection G f hf x)

theorem maximalAbelianDeckProjection_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    Function.Surjective (maximalAbelianDeckProjection G f hf x) := by
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  exact (pointedSecondDeckEquiv G f hf x).surjective.comp
    (actualDeckMaxAbelianProjection_surjective G f hf x)

theorem maximalAbelianDeckProjection_ker {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    (maximalAbelianDeckProjection G f hf x).ker =
      commutator ↥(deck G f) := by
  letI : ((maximalAbelianIntermediateSubgroup G f x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  change ((pointedSecondDeckEquiv G f hf x).toMonoidHom.comp
    (actualDeckMaxAbelianProjection G f hf x)).ker = _
  ext ε
  change (pointedSecondDeckEquiv G f hf x
    ((actualDeckMaxAbelianProjection G f hf x) ε) = 1) ↔ _
  rw [← map_one (pointedSecondDeckEquiv G f hf x),
    (pointedSecondDeckEquiv G f hf x).injective.eq_iff]
  exact Subgroup.ext_iff.mp (actualDeckMaxAbelianProjection_ker G f hf x) ε

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19










end NT0318Inline26

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicPrimeIntermediate.lean. -/
section NT0318Inline27

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Pull back a deck subgroup to the stabilizer of the base point. -/
noncomputable def deckIntermediateSubgroup
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f)) : Subgroup G := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  let Q : Subgroup (J ⧸ H.subgroupOf J) :=
    D.comap (pointedDeckEquiv G f hf x).toMonoidHom
  exact (Q.comap (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype

theorem deckIntermediateSubgroup_bounds
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f)) :
    MulAction.stabilizer G x ≤ deckIntermediateSubgroup G f hf x D ∧
      deckIntermediateSubgroup G f hf x D ≤
        MulAction.stabilizer G (f.1 x) := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  haveI : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card]
    letI : Finite (G ⧸ H) :=
      Subgroup.quotient_finite_of_isOpen H (X.cont x)
    exact Nat.card_pos.ne'
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  constructor
  · intro h hh
    have hJ : h ∈ J := by
      change h • f.1 x = f.1 x
      rw [← f.2]
      exact congrArg f.1 hh
    let hj : J := ⟨h, hJ⟩
    change h ∈ ((D.comap (pointedDeckEquiv G f hf x).toMonoidHom).comap
      (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype
    refine ⟨hj, ?_, rfl⟩
    have hH : hj ∈ H.subgroupOf J := hh
    change pointedDeckEquiv G f hf x (QuotientGroup.mk' (H.subgroupOf J) hj) ∈ D
    have hmk : (QuotientGroup.mk' (H.subgroupOf J)) hj = 1 :=
      (QuotientGroup.eq_one_iff _).2 hH
    rw [hmk, map_one]
    exact D.one_mem
  · intro a ha
    obtain ⟨j, _, rfl⟩ := ha
    exact j.2

theorem deckIntermediateSubgroup_isOpen
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f)) :
    IsOpen (deckIntermediateSubgroup G f hf x D : Set G) :=
  Subgroup.isOpen_mono (deckIntermediateSubgroup_bounds G f hf x D).1 (X.cont x)

theorem deckIntermediateSubgroup_normalized
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) [IsCyclic ↥(deck G f)]
    (D : Subgroup ↥(deck G f)) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (deckIntermediateSubgroup G f hf x D) := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : CommGroup ↥(deck G f) := IsCyclic.commGroup
  let Q : Subgroup (J ⧸ H.subgroupOf J) :=
    D.comap (pointedDeckEquiv G f hf x).toMonoidHom
  haveI : CommGroup (J ⧸ H.subgroupOf J) :=
    (pointedDeckEquiv G f hf x).commGroup
  haveI : Q.Normal := inferInstance
  haveI : (Q.comap (QuotientGroup.mk' (H.subgroupOf J))).Normal :=
    inferInstance
  have hEq :
      ((Q.comap (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype).subgroupOf J =
        Q.comap (QuotientGroup.mk' (H.subgroupOf J)) := by
    ext j
    simp [Subgroup.mem_subgroupOf]
  have hNorm : J ≤ Subgroup.normalizer
      ((Q.comap (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype) := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer
      (by
        intro j hj
        obtain ⟨j', _, heq⟩ := hj
        exact heq ▸ j'.2)).mp
    rw [hEq]
    infer_instance
  exact hNorm

theorem deckIntermediateSubgroup_mem_iff
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f))
    (j : MulAction.stabilizer G (f.1 x)) :
    (j : G) ∈ deckIntermediateSubgroup G f hf x D ↔
      pointedDeckEquiv G f hf x
        (QuotientGroup.mk j) ∈ D := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  change (j : G) ∈
      ((D.comap (pointedDeckEquiv G f hf x).toMonoidHom).comap
        (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype ↔ _
  constructor
  · rintro ⟨j', hj', heq⟩
    have hj : j' = j := Subtype.ext heq
    subst hj
    exact hj'
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem deckIntermediateSubgroup_ne_top
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f))
    (hD : D ≠ ⊤) :
    deckIntermediateSubgroup G f hf x D ≠
      MulAction.stabilizer G (f.1 x) := by
  intro hK
  apply hD
  apply top_unique
  intro ε _
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  let q : J ⧸ H.subgroupOf J :=
    (pointedDeckEquiv G f hf x).symm ε
  have hqe : pointedDeckEquiv G f hf x q = ε :=
    (pointedDeckEquiv G f hf x).apply_symm_apply ε
  obtain ⟨j, hjq⟩ := (QuotientGroup.mk'_surjective (H.subgroupOf J)) q
  have hj : (j : G) ∈ deckIntermediateSubgroup G f hf x D := by
    rw [hK]
    exact j.2
  rw [← hqe, ← hjq]
  exact (deckIntermediateSubgroup_mem_iff G f hf x D j).1 hj

theorem deckIntermediateSubgroup_ne_bot
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f))
    (hD : D ≠ ⊥) :
    deckIntermediateSubgroup G f hf x D ≠
      MulAction.stabilizer G x := by
  intro hK
  apply hD
  apply le_bot_iff.mp
  intro ε hε
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  let q : J ⧸ H.subgroupOf J :=
    (pointedDeckEquiv G f hf x).symm ε
  have hqe : pointedDeckEquiv G f hf x q = ε :=
    (pointedDeckEquiv G f hf x).apply_symm_apply ε
  obtain ⟨j, hjq⟩ := (QuotientGroup.mk'_surjective (H.subgroupOf J)) q
  have hε' : pointedDeckEquiv G f hf x (QuotientGroup.mk j) ∈ D := by
    change pointedDeckEquiv G f hf x
      ((QuotientGroup.mk' (H.subgroupOf J)) j) ∈ D
    rw [hjq, hqe]
    exact hε
  have hj : (j : G) ∈ deckIntermediateSubgroup G f hf x D :=
    (deckIntermediateSubgroup_mem_iff G f hf x D j).2 hε'
  rw [hK] at hj
  have hq : (QuotientGroup.mk j : J ⧸ H.subgroupOf J) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hj
  have he : ε = 1 := by
    rw [← hqe, ← hjq]
    change pointedDeckEquiv G f hf x
      ((QuotientGroup.mk' (H.subgroupOf J)) j) = 1
    rw [show (QuotientGroup.mk' (H.subgroupOf J)) j = 1 from hq, map_one]
  exact Subgroup.mem_bot.mpr he

theorem intermediatePointMor_apply_base
    {X : BSet G} (hX : IsConn G X) (x : X.carrier)
    (K : Subgroup G) (hHK : MulAction.stabilizer G x ≤ K)
    (hOpen : IsOpen (K : Set G)) :
    (intermediatePointMor G hX x K hHK hOpen).1 x =
      (QuotientGroup.mk 1 : G ⧸ K) := by
  change QuotientGroup.mk (Classical.choose (hX.2 x x)) = QuotientGroup.mk 1
  apply QuotientGroup.eq.mpr
  apply hHK
  change ((Classical.choose (hX.2 x x))⁻¹ * 1) • x = x
  rw [mul_one]
  have hx := Classical.choose_spec (hX.2 x x)
  have h := congrArg (fun z => (Classical.choose (hX.2 x x))⁻¹ • z) hx
  simpa only [inv_smul_smul] using h.symm

/-- A subgroup between the two point stabilizers produces a Galois lower
cover when the original cover is Galois. -/
theorem intermediatePointMor_isGalois
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (K : Subgroup G)
    (hHK : MulAction.stabilizer G x ≤ K)
    (hKJ : K ≤ MulAction.stabilizer G (f.1 x))
    (hOpen : IsOpen (K : Set G)) :
    IsGaloisMap G (intermediatePointMor G hf.1 x K hHK hOpen) := by
  let q := intermediatePointMor G hf.1 x K hHK hOpen
  have hqx : q.1 x = (QuotientGroup.mk 1 : G ⧸ K) :=
    intermediatePointMor_apply_base G hf.1 x K hHK hOpen
  refine ⟨hf.1, quotientConnected G K hOpen, ?_⟩
  intro a b hab
  obtain ⟨s, rfl⟩ := hf.1.2 x a
  obtain ⟨t, rfl⟩ := hf.1.2 x b
  have hq : (QuotientGroup.mk s : G ⧸ K) = QuotientGroup.mk t := by
    change q.1 (s • x) = q.1 (t • x) at hab
    rw [q.2, q.2, hqx] at hab
    change (QuotientGroup.mk (s * 1) : G ⧸ K) = QuotientGroup.mk (t * 1) at hab
    simpa only [mul_one] using hab
  have hK : s⁻¹ * t ∈ K := (QuotientGroup.eq).mp hq
  let k : G := s⁻¹ * t
  have hkJ : k ∈ MulAction.stabilizer G (f.1 x) := hKJ hK
  have hfx : f.1 (k • x) = f.1 x := by
    rw [f.2]
    exact MulAction.mem_stabilizer_iff.mp hkJ
  obtain ⟨ε, hε, hpoint⟩ := hf.2.2 x (k • x) hfx.symm
  refine ⟨ε, ⟨hε.1, ?_⟩, ?_⟩
  · intro z
    obtain ⟨u, rfl⟩ := hf.1.2 x z
    rw [hε.1, hpoint, ← mul_smul]
    rw [q.2, q.2, hqx]
    change (u * k) • (QuotientGroup.mk 1 : G ⧸ K) =
      u • (QuotientGroup.mk 1 : G ⧸ K)
    apply QuotientGroup.eq.mpr
    simpa using hK
  · rw [hε.1, hpoint, ← mul_smul]
    change (s * k) • x = t • x
    dsimp [k]
    simp

/-- A strict intermediate stabilizer makes both factor degrees smaller. -/
theorem intermediate_strict_degree_bounds
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (K : Subgroup G)
    (hHK : MulAction.stabilizer G x ≤ K)
    (hKJ : K ≤ MulAction.stabilizer G (f.1 x))
    (hKH : K ≠ MulAction.stabilizer G x)
    (hKJne : K ≠ MulAction.stabilizer G (f.1 x)) :
    (MulAction.stabilizer G x).relIndex K <
        (MulAction.stabilizer G x).relIndex
          (MulAction.stabilizer G (f.1 x)) ∧
      K.relIndex (MulAction.stabilizer G (f.1 x)) <
        (MulAction.stabilizer G x).relIndex
          (MulAction.stabilizer G (f.1 x)) := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  haveI : H.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    rw [Subgroup.index_eq_card]
    letI : Finite (G ⧸ H) :=
      Subgroup.quotient_finite_of_isOpen H (X.cont x)
    exact Nat.card_pos.ne'
  have hHJ : H ≤ J := by
    intro s hs
    change s • f.1 x = f.1 x
    rw [← f.2]
    exact congrArg f.1 hs
  have hHK' : H < K := lt_of_le_of_ne hHK (Ne.symm hKH)
  have hKJ' : K < J := lt_of_le_of_ne hKJ hKJne
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_le hHK
  constructor
  · have hmul := H.relIndex_mul_relIndex K J hHK hKJ
    rw [← hmul]
    have hne : K.relIndex J ≠ 1 := by
      intro he
      exact hKJne (le_antisymm hKJ ((Subgroup.relIndex_eq_one).1 he))
    have hpos : 0 < H.relIndex K := Nat.pos_of_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := H.subgroupOf K))
    have hfactor : 1 < K.relIndex J := by
      have hpos' : 0 < K.relIndex J := Nat.pos_of_ne_zero
        (Subgroup.FiniteIndex.index_ne_zero (H := K.subgroupOf J))
      omega
    nlinarith
  · have hmul := H.relIndex_mul_relIndex K J hHK hKJ
    rw [← hmul]
    have hne : H.relIndex K ≠ 1 := by
      intro he
      exact hKH (le_antisymm hHK ((Subgroup.relIndex_eq_one).1 he)).symm
    have hpos : 0 < K.relIndex J := Nat.pos_of_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := K.subgroupOf J))
    have hfactor : 1 < H.relIndex K := by
      have hpos' : 0 < H.relIndex K := Nat.pos_of_ne_zero
        (Subgroup.FiniteIndex.index_ne_zero (H := H.subgroupOf K))
      omega
    nlinarith

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19








end NT0318Inline27

/- Inlined, preserving attribution, from .workspace/tmp/NT0318FiberStabilizerIndex.lean. -/
section NT0318Inline28

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The fiber of a connected equivariant map is the quotient of the base
stabilizer by the source stabilizer. -/
noncomputable def fiberStabilizerEquiv
    {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X)
    (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x) ⧸
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x))) ≃
      {a : X.carrier // f.1 a = f.1 x} := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  let φ : J ⧸ H.subgroupOf J → {a : X.carrier // f.1 a = f.1 x} :=
    Quotient.lift
      (fun j : J => ⟨(j : G) • x, by
          rw [f.2]
          exact MulAction.mem_stabilizer_iff.mp j.2⟩)
      (by
        intro j k h
        apply Subtype.ext
        have hH : (j : G)⁻¹ * k ∈ H := by
          have hh : j⁻¹ * k ∈ H.subgroupOf J := by
            exact (QuotientGroup.leftRel_apply.mp h)
          exact hh
        have hx : ((j : G)⁻¹ * k) • x = x := hH
        calc
          (j : G) • x = (j : G) • (((j : G)⁻¹ * k) • x) := by rw [hx]
          _ = (k : G) • x := by simp [mul_smul])
  refine Equiv.ofBijective φ ?_
  constructor
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b =>
        apply QuotientGroup.eq.mpr
        have hpoint : (a : G) • x = (b : G) • x :=
          congrArg (fun q : {a : X.carrier // f.1 a = f.1 x} => q.1) hab
        change ((a : G)⁻¹ * b) • x = x
        rw [mul_smul, ← hpoint, inv_smul_smul]
  · intro a
    obtain ⟨s, hs⟩ := hX.2 x a.1
    have hsJ : s ∈ J := by
      change s • f.1 x = f.1 x
      rw [← f.2, hs, a.2]
    refine ⟨QuotientGroup.mk (⟨s, hsJ⟩ : J), ?_⟩
    exact Subtype.ext hs

theorem fiber_card_eq_stabilizer_relIndex
    {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X)
    (x : X.carrier) :
    Nat.card {a : X.carrier // f.1 a = f.1 x} =
      (MulAction.stabilizer G x).relIndex
        (MulAction.stabilizer G (f.1 x)) := by
  exact (Nat.card_congr (fiberStabilizerEquiv G f hX x)).symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline28

/- Inlined, preserving attribution, from .workspace/tmp/NT0318DeckIntermediateIndex.lean. -/
section NT0318Inline29

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deckIntermediate_relIndex_eq_deck_index
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (D : Subgroup ↥(deck G f)) :
    (deckIntermediateSubgroup G f hf x D).relIndex
      (MulAction.stabilizer G (f.1 x)) = D.index := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  let K := deckIntermediateSubgroup G f hf x D
  have hKJ := (deckIntermediateSubgroup_bounds G f hf x D).2
  haveI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  let Q : Subgroup (J ⧸ H.subgroupOf J) :=
    D.comap (pointedDeckEquiv G f hf x).toMonoidHom
  have hKQ : K.subgroupOf J =
      Q.comap (QuotientGroup.mk' (H.subgroupOf J)) := by
    ext j
    exact deckIntermediateSubgroup_mem_iff G f hf x D j
  change (K.subgroupOf J).index = D.index
  rw [hKQ]
  calc
    (Q.comap (QuotientGroup.mk' (H.subgroupOf J))).index = Q.index :=
      Q.index_comap_of_surjective
        (QuotientGroup.mk'_surjective (H.subgroupOf J))
    _ = D.index := D.index_comap_of_surjective
      (pointedDeckEquiv G f hf x).surjective

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline29

/- Inlined, preserving attribution, from .workspace/tmp/NT0318PrimeQuotientRoot.lean. -/
section NT0318Inline30

namespace NT0318PrimeQuotientRoot

/-- A maximal subgroup of a finite abelian group has a prime cyclic quotient. -/
theorem prime_cyclic_quotient_of_coatom
    {Q : Type*} [CommGroup Q] [Finite Q]
    (H : Subgroup Q) (hH : IsCoatom H) :
    (Nat.card (Q ⧸ H)).Prime ∧ IsCyclic (Q ⧸ H) := by
  letI : Nontrivial (Q ⧸ H) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    have htop : H = ⊤ := by
      apply top_unique
      intro x hx
      apply (QuotientGroup.eq_one_iff x).mp
      exact hs.elim _ _
    exact hH.ne_top htop
  letI : IsSimpleGroup (Q ⧸ H) := by
    constructor
    intro S hS
    have hle : H ≤ S.comap (QuotientGroup.mk' H) := by
      intro x hx
      change QuotientGroup.mk x ∈ S
      have hq : (QuotientGroup.mk x : Q ⧸ H) = 1 :=
        (QuotientGroup.eq_one_iff x).mpr hx
      rw [hq]
      exact S.one_mem
    have hcases := hH.le_iff.mp hle
    rcases hcases with htop | heq
    · right
      apply top_unique
      intro x hx
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H x
      change y ∈ S.comap (QuotientGroup.mk' H)
      rw [htop]
      trivial
    · left
      apply le_antisymm
      · intro x hx
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H x
        have hy : y ∈ S.comap (QuotientGroup.mk' H) := hx
        rw [heq] at hy
        change QuotientGroup.mk y = 1
        exact (QuotientGroup.eq_one_iff y).mpr hy
      · exact bot_le
  exact ⟨IsSimpleGroup.prime_card, inferInstance⟩

/-- The quotient choice needed in finite abelian degree induction. -/
theorem exists_prime_cyclic_quotient
    (Q : Type*) [CommGroup Q] [Finite Q] [Nontrivial Q] :
    ∃ H : Subgroup Q, IsCoatom H ∧
      (Nat.card (Q ⧸ H)).Prime ∧ IsCyclic (Q ⧸ H) := by
  obtain ⟨H, hH⟩ := IsCoatomic.exists_coatom (α := Subgroup Q)
  exact ⟨H, hH, prime_cyclic_quotient_of_coatom H hH⟩





end NT0318PrimeQuotientRoot

end NT0318Inline30

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicProperTower.lean. -/
section NT0318Inline31

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem stabilizer_quotient_one (K : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K) = K := by
  ext s
  change s • (QuotientGroup.mk (1 : G) : G ⧸ K) =
    QuotientGroup.mk (1 : G) ↔ s ∈ K
  simp [QuotientGroup.eq]

/-- A proper nontrivial deck subgroup yields an actual Galois tower whose
two degrees are smaller than the original one. -/
theorem cyclic_proper_tower
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    [IsCyclic ↥(deck G f)]
    (x : X.carrier)
    (hdegree : Nat.card {a : X.carrier // f.1 a = f.1 x} ≠ 1)
    (hcomposite : ¬ Nat.Prime
      (Nat.card {a : X.carrier // f.1 a = f.1 x})) :
    ∃ (Z : BSet G) (q : X ⟶ Z) (g : Z ⟶ Y),
      q ≫ g = f ∧ IsGaloisMap G q ∧ IsGaloisMap G g ∧
      Nat.card {a : X.carrier // q.1 a = q.1 x} <
        Nat.card {a : X.carrier // f.1 a = f.1 x} ∧
      Nat.card {a : Z.carrier // g.1 a = g.1 (q.1 x)} <
        Nat.card {a : X.carrier // f.1 a = f.1 x} := by
  have hcard : Nat.card ↥(deck G f) ≠ 1 := by
    rw [deck_card_eq_fiber_card G f hf x]
    exact hdegree
  have hcomp : ¬ Nat.Prime (Nat.card ↥(deck G f)) := by
    rw [deck_card_eq_fiber_card G f hf x]
    exact hcomposite
  obtain ⟨D, hDbot, hDtop⟩ :=
    deck_exists_proper_prime_subgroup G f hcard hcomp
  let K := deckIntermediateSubgroup G f hf x D
  have hHK := (deckIntermediateSubgroup_bounds G f hf x D).1
  have hKJ := (deckIntermediateSubgroup_bounds G f hf x D).2
  have hOpen := deckIntermediateSubgroup_isOpen G f hf x D
  have hNorm := deckIntermediateSubgroup_normalized G f hf x D
  have hKH := deckIntermediateSubgroup_ne_bot G f hf x D hDbot
  have hKJne := deckIntermediateSubgroup_ne_top G f hf x D hDtop
  let Z := quotObj G K hOpen
  let q : X ⟶ Z := intermediatePointMor G hf.1 x K hHK hOpen
  let g : Z ⟶ Y := quotientPointMor G K hOpen (f.1 x) hKJ
  have hq : IsGaloisMap G q :=
    intermediatePointMor_isGalois G f hf x K hHK hKJ hOpen
  have hg : IsGaloisMap G g :=
    quotientPointMor_isGalois_of_normalizer G K hOpen
      hf.2.1 (f.1 x) hKJ hNorm
  have hfac : q ≫ g = f :=
    intermediatePointMor_factor G f hf.1 x K hHK hKJ hOpen
  have hqx : q.1 x = (QuotientGroup.mk 1 : G ⧸ K) :=
    intermediatePointMor_apply_base G hf.1 x K hHK hOpen
  have hstabq : MulAction.stabilizer G (q.1 x) = K := by
    rw [hqx]
    exact stabilizer_quotient_one G K
  have hfgx : g.1 (q.1 x) = f.1 x := by
    exact congrArg (fun h : X ⟶ Y => h.1 x) hfac
  obtain ⟨hfirst, hsecond⟩ :=
    intermediate_strict_degree_bounds G f hf x K hHK hKJ hKH hKJne
  refine ⟨Z, q, g, hfac, hq, hg, ?_, ?_⟩
  · rw [fiber_card_eq_stabilizer_relIndex G q hq.1 x,
      fiber_card_eq_stabilizer_relIndex G f hf.1 x, hstabq]
    exact hfirst
  · rw [fiber_card_eq_stabilizer_relIndex G g hg.1 (q.1 x),
      fiber_card_eq_stabilizer_relIndex G f hf.1 x,
      hfgx, hstabq]
    exact hsecond

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline31

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianProperTower.lean. -/
section NT0318Inline32

set_option maxRecDepth 2000

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem stabilizer_quotient_one' (K : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ K) = K := by
  ext s
  change s • (QuotientGroup.mk (1 : G) : G ⧸ K) =
    QuotientGroup.mk (1 : G) ↔ s ∈ K
  simp [QuotientGroup.eq]

theorem deckIntermediateSubgroup_normalized_of_comm
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hcomm : ∀ e₁ e₂ : ↥(deck G f), e₁ * e₂ = e₂ * e₁)
    (D : Subgroup ↥(deck G f)) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (deckIntermediateSubgroup G f hf x D) := by
  let H := MulAction.stabilizer G x
  let J := MulAction.stabilizer G (f.1 x)
  haveI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  letI : CommGroup ↥(deck G f) := ⟨hcomm⟩
  let Q : Subgroup (J ⧸ H.subgroupOf J) :=
    D.comap (pointedDeckEquiv G f hf x).toMonoidHom
  haveI : CommGroup (J ⧸ H.subgroupOf J) :=
    (pointedDeckEquiv G f hf x).commGroup
  haveI : Q.Normal := inferInstance
  haveI : (Q.comap (QuotientGroup.mk' (H.subgroupOf J))).Normal :=
    inferInstance
  have hEq :
      ((Q.comap (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype).subgroupOf J =
        Q.comap (QuotientGroup.mk' (H.subgroupOf J)) := by
    ext j
    simp [Subgroup.mem_subgroupOf]
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer
    (by
      intro j hj
      obtain ⟨j', _, heq⟩ := hj
      exact heq ▸ j'.2)).mp
  change ((Q.comap (QuotientGroup.mk' (H.subgroupOf J))).map J.subtype).subgroupOf J |>.Normal
  rw [hEq]
  infer_instance

theorem abelian_proper_prime_quotient_tower
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (hcomm : ∀ e₁ e₂ : ↥(deck G f), e₁ * e₂ = e₂ * e₁)
    (x : X.carrier)
    (hdegree : Nat.card {a : X.carrier // f.1 a = f.1 x} ≠ 1)
    (hcomposite : ¬ Nat.Prime
      (Nat.card {a : X.carrier // f.1 a = f.1 x})) :
    ∃ (Z : BSet G) (q : X ⟶ Z) (g : Z ⟶ Y),
      q ≫ g = f ∧ IsGaloisMap G q ∧ IsGaloisMap G g ∧
      Nat.Prime (Nat.card {a : Z.carrier // g.1 a = g.1 (q.1 x)}) ∧
      Nat.card {a : X.carrier // q.1 a = q.1 x} <
        Nat.card {a : X.carrier // f.1 a = f.1 x} ∧
      Nat.card {a : Z.carrier // g.1 a = g.1 (q.1 x)} <
        Nat.card {a : X.carrier // f.1 a = f.1 x} := by
  letI : CommGroup ↥(deck G f) := ⟨hcomm⟩
  have hcard : Nat.card ↥(deck G f) ≠ 1 := by
    rw [deck_card_eq_fiber_card G f hf x]
    exact hdegree
  letI : Nontrivial ↥(deck G f) := by
    by_contra h
    haveI : Subsingleton ↥(deck G f) := not_nontrivial_iff_subsingleton.mp h
    exact hcard (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩)
  obtain ⟨D, hD, hp, _⟩ :=
    NT0318PrimeQuotientRoot.exists_prime_cyclic_quotient
      ↥(deck G f)
  have hDtop : D ≠ ⊤ := hD.ne_top
  have hDbot : D ≠ ⊥ := by
    intro hDbot
    have hprime : Nat.Prime (Nat.card ↥(deck G f)) := by
      rw [hDbot] at hp
      have heq : Nat.card (↥(deck G f) ⧸ (⊥ : Subgroup ↥(deck G f))) =
          Nat.card ↥(deck G f) :=
        Nat.card_congr QuotientGroup.quotientBot.toEquiv
      rw [heq] at hp
      exact hp
    apply hcomposite
    rw [← deck_card_eq_fiber_card G f hf x]
    exact hprime
  let K := deckIntermediateSubgroup G f hf x D
  have hHK := (deckIntermediateSubgroup_bounds G f hf x D).1
  have hKJ := (deckIntermediateSubgroup_bounds G f hf x D).2
  have hOpen := deckIntermediateSubgroup_isOpen G f hf x D
  have hNorm : MulAction.stabilizer G (f.1 x) ≤ Subgroup.normalizer K := by
    exact deckIntermediateSubgroup_normalized_of_comm G f hf x hcomm D
  let Z := quotObj G K hOpen
  let q : X ⟶ Z := intermediatePointMor G hf.1 x K hHK hOpen
  let g : Z ⟶ Y := quotientPointMor G K hOpen (f.1 x) hKJ
  have hq : IsGaloisMap G q :=
    intermediatePointMor_isGalois G f hf x K hHK hKJ hOpen
  have hg : IsGaloisMap G g :=
    quotientPointMor_isGalois_of_normalizer G K hOpen
      hf.2.1 (f.1 x) hKJ hNorm
  have hfac : q ≫ g = f :=
    intermediatePointMor_factor G f hf.1 x K hHK hKJ hOpen
  have hqx : q.1 x = (QuotientGroup.mk 1 : G ⧸ K) :=
    intermediatePointMor_apply_base G hf.1 x K hHK hOpen
  have hstabq : MulAction.stabilizer G (q.1 x) = K := by
    rw [hqx]
    exact stabilizer_quotient_one' G K
  have hfgx : g.1 (q.1 x) = f.1 x :=
    congrArg (fun h : X ⟶ Y => h.1 x) hfac
  have hstrict := intermediate_strict_degree_bounds G f hf x K hHK hKJ
    (deckIntermediateSubgroup_ne_bot G f hf x D hDbot)
    (deckIntermediateSubgroup_ne_top G f hf x D hDtop)
  refine ⟨Z, q, g, hfac, hq, hg, ?_, ?_, ?_⟩
  · rw [fiber_card_eq_stabilizer_relIndex G g hg.1 (q.1 x),
      hfgx, hstabq, deckIntermediate_relIndex_eq_deck_index G f hf x D,
      Subgroup.index_eq_card]
    exact hp
  · rw [fiber_card_eq_stabilizer_relIndex G q hq.1 x,
      fiber_card_eq_stabilizer_relIndex G f hf.1 x, hstabq]
    exact hstrict.1
  · rw [fiber_card_eq_stabilizer_relIndex G g hg.1 (q.1 x),
      fiber_card_eq_stabilizer_relIndex G f hf.1 x,
      hfgx, hstabq]
    exact hstrict.2

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline32

/- Inlined, preserving attribution, from .workspace/tmp/NT0318IsoMackeyPullPush.lean. -/
section NT0318Inline33

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Pulling a push along an isomorphism moves the target of the push. -/
theorem modulation_pull_iso_push
    (A : GModulation G) {Q Y Z : BSet G}
    (q : Q ⟶ Y) (t : Z ⟶ Y) (u : Y ⟶ Z)
    (hut : u ≫ t = 𝟙 Y) (htu : t ≫ u = 𝟙 Z)
    (b : A.obj Q) :
    A.pull t (A.push q b) = A.push (q ≫ u) b := by
  have hcart : IsCartesianSq G Q Y Q Z (𝟙 Q) (q ≫ u) q t := by
    constructor
    · intro w
      have heq := congrArg (fun f : Y ⟶ Y => f.1 (q.1 w)) hut
      exact heq.symm
    · intro a z haz
      refine ⟨a, ⟨rfl, ?_⟩, ?_⟩
      · have hh := congrArg u.1 haz
        simpa only [Function.comp_apply] using hh.trans (by
          have he : u.1 (t.1 z) = z :=
            congrArg (fun f : Z ⟶ Z => f.1 z) htu
          exact he)
      · intro w hw
        exact hw.1
  have hm := A.mackey (𝟙 Q) (q ≫ u) q t hcart
  have hid := A.pull_id Q
  change (A.push (q ≫ u)).comp (A.pull (𝟙 Q)) =
    (A.pull t).comp (A.push q) at hm
  rw [hid] at hm
  exact (DFunLike.congr_fun hm b).symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline33

/- Inlined, preserving attribution, from .workspace/tmp/NT0318DeckPrimeTransport.lean. -/
section NT0318Inline34

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deckMor_inv_right {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) :
    deckMor G g σ ≫ deckMor G g σ⁻¹ = 𝟙 Y := by
  apply Subtype.ext
  funext y
  change σ⁻¹.1 (σ.1 y) = y
  exact Equiv.symm_apply_apply σ.1 y

theorem deckMor_inv_left {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) :
    deckMor G g σ⁻¹ ≫ deckMor G g σ = 𝟙 Y := by
  apply Subtype.ext
  funext y
  change σ.1 (σ⁻¹.1 y) = y
  exact Equiv.apply_symm_apply σ.1 y

theorem deckMor_stabilizer_eq {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) (y : Y.carrier) :
    MulAction.stabilizer G ((deckMor G g σ⁻¹).1 y) =
      MulAction.stabilizer G y := by
  ext τ
  constructor
  · intro hτ
    have he := congrArg (deckMor G g σ).1
      (MulAction.mem_stabilizer_iff.mp hτ)
    have hcomm := (deckMor G g σ).2 τ ((deckMor G g σ⁻¹).1 y)
    have hinv := congrArg (fun f : Y ⟶ Y => f.1 y)
      (deckMor_inv_left G g σ)
    apply MulAction.mem_stabilizer_iff.mpr
    change (deckMor G g σ).1 ((deckMor G g σ⁻¹).1 y) = y at hinv
    calc
      τ • y = τ • (deckMor G g σ).1 ((deckMor G g σ⁻¹).1 y) := by rw [hinv]
      _ = (deckMor G g σ).1
        (τ • (deckMor G g σ⁻¹).1 y) := hcomm.symm
      _ = (deckMor G g σ).1 ((deckMor G g σ⁻¹).1 y) := he
      _ = y := hinv
  · intro hτ
    apply MulAction.mem_stabilizer_iff.mpr
    have he := congrArg (deckMor G g σ⁻¹).1
      (MulAction.mem_stabilizer_iff.mp hτ)
    simpa only [(deckMor G g σ⁻¹).2 τ y] using he

theorem deckMor_inertia_eq
    (d : G → ZHatModel) (hd : ∀ τ υ : G, d (τ * υ) = d τ + d υ)
    {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) (y : Y.carrier) :
    inertiaSub G d hd ((deckMor G g σ⁻¹).1 y) =
      inertiaSub G d hd y := by
  simp only [inertiaSub, deckMor_stabilizer_eq G g σ y]

theorem deckMor_absoluteDegree_eq
    (d : G → ZHatModel) {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) (y : Y.carrier) :
    absoluteDegree G d ((deckMor G g σ⁻¹).1 y) =
      absoluteDegree G d y := by
  unfold absoluteDegree dImg
  rw [deckMor_stabilizer_eq G g σ y]

theorem deck_pull_quotientPoint_push
    (A : GModulation G) {Y Z : BSet G} (g : Y ⟶ Z)
    (σ : ↥(deck G g)) (S : OpenSubgroup G)
    (y : Y.carrier)
    (hS : S.toSubgroup ≤ MulAction.stabilizer G y)
    (hS' : S.toSubgroup ≤
      MulAction.stabilizer G ((deckMor G g σ⁻¹).1 y))
    (π : A.obj (quotObj G S S.isOpen)) :
    A.pull (deckMor G g σ)
      (A.push (quotientPointMor G S.toSubgroup S.isOpen y hS) π) =
    A.push (quotientPointMor G S.toSubgroup S.isOpen
      ((deckMor G g σ⁻¹).1 y) hS') π := by
  let q := quotientPointMor G S.toSubgroup S.isOpen y hS
  let t := deckMor G g σ
  let u := deckMor G g σ⁻¹
  have hmove : q ≫ u =
      quotientPointMor G S.toSubgroup S.isOpen (u.1 y) hS' := by
    apply Subtype.ext
    funext w
    induction w using QuotientGroup.induction_on with
    | _ τ =>
      change u.1 (τ • y) = τ • u.1 y
      exact u.2 τ y
  rw [← hmove]
  exact modulation_pull_iso_push G A q t u
    (deckMor_inv_left G g σ) (deckMor_inv_right G g σ) π

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline34

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianMovedPoint.lean. -/
section NT0318Inline35

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A commuting full deck lift preserves the element of `G` that represents a
lower deck transformation at a point. -/
theorem commutingDeck_movedPoint_frobenius
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ε : ↥(deck G f)) (δ : ↥(deck G (f ≫ g)))
    (hcomm : deckTowerIncl G f g ε * δ = δ * deckTowerIncl G f g ε)
    (x : X.carrier) (τ : G) (hε : ε.1 x = τ • x) :
    ε.1 (δ⁻¹.1 x) = τ • (δ⁻¹.1 x) := by
  have hc := congrArg (fun a : ↥(deck G (f ≫ g)) => a.1 (δ⁻¹.1 x)) hcomm
  have hpoint : ε.1 (δ⁻¹.1 x) = δ⁻¹.1 (ε.1 x) := by
    change ε.1 (δ.1 (δ⁻¹.1 x)) =
      δ.1 (ε.1 (δ⁻¹.1 x)) at hc
    have hh := congrArg δ⁻¹.1 hc
    simpa using hh.symm
  rw [hpoint, hε]
  exact δ⁻¹.2.1 τ x

/-- The projected upper deck element moves the intermediate point in the
same way as the full deck lift. -/
theorem projectedDeck_movedPoint
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (δ : ↥(deck G (f ≫ g))) (x : X.carrier) :
    f.1 (δ⁻¹.1 x) =
      (deckTowerProjection G f g hfg hg δ)⁻¹.1 (f.1 x) := by
  have hp := deckTowerProjection_apply G f g hfg hg δ⁻¹ x
  simpa only [map_inv] using hp.symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline35

/- Inlined, preserving attribution, from .workspace/tmp/NT0318DeckNormPullNaturality.lean. -/
section NT0318Inline36

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deck_pull_lower_push
    (A : GModulation G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (δ : ↥(deck G (f ≫ g)))
    (a : A.obj X) :
    A.pull (deckMor G g (deckTowerProjection G f g hfg hg δ))
      (A.push f a) =
    A.push f (A.pull (deckMor G (f ≫ g) δ) a) := by
  let σ := deckTowerProjection G f g hfg hg δ
  let t := deckMor G g σ
  let s := deckMor G (f ≫ g) δ
  have hcart : IsCartesianSq G X Y X Y s f f t := by
    constructor
    · intro w
      exact (deckTowerProjection_apply G f g hfg hg δ w).symm
    · intro a b hab
      refine ⟨δ⁻¹.1 a, ?_, ?_⟩
      · constructor
        · exact Equiv.apply_symm_apply δ.1 a
        · have hp := deckTowerProjection_apply G f g hfg hg δ⁻¹ a
          rw [map_inv] at hp
          have hb := congrArg σ⁻¹.1 hab
          have hσinv : σ⁻¹.1 (σ.1 b) = b := Equiv.symm_apply_apply σ.1 b
          exact hp.symm.trans (hb.trans hσinv)
      · intro w hw
        have hwδ : δ.1 w = a := hw.1
        have heq : δ.1 w = δ.1 (δ⁻¹.1 a) := by
          rw [hwδ]
          exact (Equiv.apply_symm_apply δ.1 a).symm
        exact δ.1.injective heq
  have hm := A.mackey s f f t hcart
  change (A.push f).comp (A.pull s) =
    (A.pull t).comp (A.push f) at hm
  exact (DFunLike.congr_fun hm a).symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline36

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianUpperAction.lean. -/
section NT0318Inline37

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem upperDeck_action_trivial_on_lower_normQuotient
    (d : G → ZHatModel) (hd : ∀ τ υ : G, d (τ * υ) = d τ + d υ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (hcommDeck : ∀ e₁ e₂ : ↥(deck G (f ≫ g)), e₁ * e₂ = e₂ * e₁)
    (r_f : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr_f : IsReciprocity G d hd Zmod ιZ A v f r_f)
    (hsurj : Function.Surjective r_f)
    (σ : ↥(deck G g)) (b : A.obj Y) :
    A.pull (deckMor G g σ) b - b ∈ (A.push f).range := by
  obtain ⟨δ, hδ⟩ :=
    deckTowerProjection_surjective G f g hfg hg σ
  let x : X.carrier := Classical.choice hf.1.1
  let x' : X.carrier := δ⁻¹.1 x
  let y : Y.carrier := f.1 x
  let y' : Y.carrier := f.1 x'
  have hproject : y' = (deckMor G g σ⁻¹).1 y := by
    have hp := projectedDeck_movedPoint G f g hfg hg δ x
    rw [hδ] at hp
    exact hp
  have hstabY : MulAction.stabilizer G y' = MulAction.stabilizer G y := by
    rw [hproject]
    exact deckMor_stabilizer_eq G g σ y
  have hdegree : absoluteDegree G d y' = absoluteDegree G d y := by
    rw [hproject]
    exact deckMor_absoluteDegree_eq G d g σ y
  have hinertia : inertiaSub G d hd x' = inertiaSub G d hd x := by
    exact deckMor_inertia_eq G d hd (f ≫ g) δ x
  have haction : ∀ ε : ↥(deck G f),
      ∀ b : A.obj Y,
      Multiplicative.toAdd (r_f ε) = QuotientAddGroup.mk b →
      QuotientAddGroup.mk (A.pull (deckMor G g σ) b) =
        Multiplicative.toAdd (r_f ε) := by
    intro ε
    intro b hb
    obtain ⟨τ, S, hτ, hε, hdeg, _, hS, hSigma⟩ :=
      NT0317Open.joint_positive_deck_lift_open G d hd hd_cont hd_surj
        f g hf x ε
    have hτ' : τ ∈ MulAction.stabilizer G y' := by
      rw [hstabY]
      exact hτ
    have hcomm : deckTowerIncl G f g ε * δ =
        δ * deckTowerIncl G f g ε := hcommDeck _ _
    have hε' : ε.1 x' = τ • x' :=
      commutingDeck_movedPoint_frobenius G f g ε δ
        hcomm x τ hε
    have hdeg' : ∃ n : ℕ, 0 < n ∧
        d τ = ((n * absoluteDegree G d y' : ℕ) : ZHatModel) := by
      rw [hdegree]
      exact hdeg
    have hS' : S.toSubgroup ≤ MulAction.stabilizer G y' := by
      rw [hstabY]
      exact hS
    have hSigma' : S.toSubgroup =
        (Subgroup.zpowers τ ⊔ inertiaSub G d hd x').topologicalClosure := by
      rw [hinertia]
      exact hSigma
    obtain ⟨V, hZint, _, _, hV⟩ := hv
    have hone : (1 : ZHatModel) ∈ V := by simpa using hZint 1
    have hmem : (1 : ZHatModel) ∈
        AddSubgroup.map (ιZ (quotObj G S S.isOpen)
          (quotient_connected G S)).toAddMonoidHom
          (v.app (quotObj G S S.isOpen)).range := by
      rw [hV (quotObj G S S.isOpen) (quotient_connected G S)]
      exact hone
    obtain ⟨a, ⟨π, rfl⟩, hπ⟩ := hmem
    have hr₁ := hr_f x ε τ hτ hε hdeg S hS hSigma π hπ
    have hr₂ := hr_f x' ε τ hτ' hε' hdeg' S hS' hSigma' π hπ
    have hmove := deck_pull_quotientPoint_push G A g σ S y hS
      (by rw [← hproject]; exact hS') π
    have hr₁' : QuotientAddGroup.mk
        (A.push (quotientPointMor G S S.isOpen y hS) π) =
        (QuotientAddGroup.mk b : A.obj Y ⧸ (A.push f).range) := by
      have hh := congrArg Multiplicative.toAdd hr₁
      exact hh.symm.trans hb
    have hr₂' : QuotientAddGroup.mk
        (A.push (quotientPointMor G S S.isOpen y' hS') π) =
        (Multiplicative.toAdd (r_f ε) : A.obj Y ⧸ (A.push f).range) := by
      exact (congrArg Multiplicative.toAdd hr₂).symm
    have hres : (A.push f).range ≤
        (A.push f).range.comap (A.pull (deckMor G g σ)) := by
      rintro c ⟨a, rfl⟩
      have hh := deck_pull_lower_push G A f g hfg hg δ a
      rw [hδ] at hh
      exact ⟨A.pull (deckMor G (f ≫ g) δ) a, hh.symm⟩
    let pullQ :
        (A.obj Y ⧸ (A.push f).range) →+
          (A.obj Y ⧸ (A.push f).range) :=
      QuotientAddGroup.map _ _ (A.pull (deckMor G g σ)) hres
    have hpull := congrArg (fun q => pullQ q) hr₁'
    change QuotientAddGroup.mk
      (A.pull (deckMor G g σ)
        (A.push (quotientPointMor G S S.isOpen y hS) π)) =
      QuotientAddGroup.mk (A.pull (deckMor G g σ) b) at hpull
    rw [hmove] at hpull
    have hmove' : A.pull (deckMor G g σ)
        (A.push (quotientPointMor G S S.isOpen y hS) π) =
        A.push (quotientPointMor G S S.isOpen y' hS') π := by
      have hm := hmove
      have hmor : quotientPointMor G S S.isOpen
          ((deckMor G g σ⁻¹).1 y)
          (by rw [← hproject]; exact hS') =
          quotientPointMor G S S.isOpen y' hS' := by
        apply Subtype.ext
        funext w
        induction w using QuotientGroup.induction_on with
        | _ τ =>
          change τ • (deckMor G g σ⁻¹).1 y = τ • y'
          rw [← hproject]
      rw [hmor] at hm
      exact hm
    have hqmove := congrArg
      (fun c : A.obj Y => (QuotientAddGroup.mk c :
        A.obj Y ⧸ (A.push f).range)) hmove'
    have hq : (QuotientAddGroup.mk
        (A.push (quotientPointMor G S S.isOpen y' hS') π) :
          A.obj Y ⧸ (A.push f).range) =
        QuotientAddGroup.mk (A.pull (deckMor G g σ) b) := by
      have hm : QuotientAddGroup.mk
          (A.pull (deckMor G g σ)
            (A.push (quotientPointMor G S S.isOpen y hS) π)) =
          (QuotientAddGroup.mk
            (A.push (quotientPointMor G S S.isOpen y' hS') π) :
              A.obj Y ⧸ (A.push f).range) := hqmove
      have hpull' : QuotientAddGroup.mk
          (A.pull (deckMor G g σ)
            (A.push (quotientPointMor G S S.isOpen y hS) π)) =
          (QuotientAddGroup.mk
            (A.pull (deckMor G g σ) b) :
              A.obj Y ⧸ (A.push f).range) := by
        rw [hmove]
        exact hpull
      exact hm.symm.trans hpull'
    exact hq.symm.trans hr₂'
  obtain ⟨ε, hε⟩ := hsurj (Multiplicative.ofAdd (QuotientAddGroup.mk b))
  have hε' : Multiplicative.toAdd (r_f ε) = QuotientAddGroup.mk b := by
    exact congrArg Multiplicative.toAdd hε
  have hh := haction ε b hε'
  have hzero : (QuotientAddGroup.mk
      (A.pull (deckMor G g σ) b - b) :
        A.obj Y ⧸ (A.push f).range) = 0 := by
    change (QuotientAddGroup.mk (A.pull (deckMor G g σ) b) :
      A.obj Y ⧸ (A.push f).range) - QuotientAddGroup.mk b = 0
    rw [hh, hε']
    exact sub_self _
  exact (QuotientAddGroup.eq_zero_iff _).mp hzero

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline37

/- Inlined, preserving attribution, from .workspace/tmp/NT0318UpperCyclicNormInjectivity.lean. -/
section NT0318Inline38

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Hyp19 for the upper cyclic map makes the lower norm quotient inject into
the full quotient whenever the upper generator acts trivially on it. -/
theorem towerNormQuotientPush_injective_of_upper_cyclic
    (A : GModulation G) (h19 : IV_6_ex19.Hyp19 G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : IsGaloisMap G g)
    (σ : ↥(deck G g))
    (hgen : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σ ^ k)
    (z : Z.carrier)
    (htrivial : ∀ b : A.obj Y,
      A.pull (deckMor G g σ) b - b ∈ (A.push f).range) :
    Function.Injective (towerNormQuotientPush G A f g) := by
  have hzero : ∀ q,
      towerNormQuotientPush G A f g q = 0 → q = 0 := by
    intro q hq
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (A.push g b) = 0 at hq
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq
    have hker : b - A.push f a ∈ (A.push g).ker := by
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub]
      rw [A.push_comp] at ha
      exact sub_eq_zero.mpr ha.symm
    rw [(h19 Y Z g hg σ hgen z).2] at hker
    obtain ⟨c, hc⟩ := hker
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    have hmem := htrivial c
    change A.pull (deckMor G g σ) c - c = b - A.push f a at hc
    rw [hc] at hmem
    have hb : b = (b - A.push f a) + A.push f a := by abel
    rw [hb]
    exact AddSubgroup.add_mem _ hmem ⟨a, rfl⟩
  intro q₁ q₂ hq
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hq, sub_self]

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline38

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianTowerActual.lean. -/
section NT0318Inline39

set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem abelian_tower_actual_bijective_upper_cyclic
    (d : G → ZHatModel) (hd : ∀ τ υ : G, d (τ * υ) = d τ + d υ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hfg : IsGaloisMap G (f ≫ g))
    (hcomm : ∀ e₁ e₂ : ↥(deck G (f ≫ g)), e₁ * e₂ = e₂ * e₁)
    (σ : ↥(deck G g))
    (hgen : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σ ^ k)
    (hleft : Function.Bijective (r X Y f hf))
    (hright : Function.Bijective (r Y Z g hg)) :
    Function.Bijective (r X Z (f ≫ g) hfg) := by
  let x : X.carrier := Classical.choice hfg.1.1
  have htrivial : ∀ b : A.obj Y,
      A.pull (deckMor G g σ) b - b ∈ (A.push f).range :=
    upperDeck_action_trivial_on_lower_normQuotient G d hd hd_cont hd_surj
      Zmod ιZ hZ A v hv f g hf hg hfg hcomm
      ((r X Y f hf).comp Abelianization.of) (hr X Y f hf)
      (by
        intro q
        obtain ⟨e, he⟩ := hleft.2 q
        obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective
          (commutator ↥(deck G f)) e
        exact ⟨ε, he⟩) σ
  have hiC : Function.Injective (towerNormQuotientPush G A f g) :=
    towerNormQuotientPush_injective_of_upper_cyclic G A h19 f g hg σ hgen
      (g.1 (f.1 x)) htrivial
  letI : CommGroup ↥(deck G (f ≫ g)) := ⟨hcomm⟩
  letI : CommGroup ↥(deck G f) :=
    MonoidHom.commGroupOfInjective (deckTowerIncl G f g)
      (deckTowerIncl_injective G f g)
  letI : CommGroup ↥(deck G g) :=
    MonoidHom.commGroupOfSurjective
      (deckTowerProjection G f g hfg hg)
      (deckTowerProjection_surjective G f g hfg hg)
  let iB := (Abelianization.map (deckTowerIncl G f g)).toAdditive
  let pB := (Abelianization.map
    (deckTowerProjection G f g hfg hg)).toAdditive
  have hrow : Function.Exact iB pB ∧ Function.Surjective pB :=
    ⟨abelianization_exact_of_commutative
      (deckTowerIncl G f g) (deckTowerProjection G f g hfg hg)
      (deckTowerProjection_ker G f g hfg hg),
      abelianization_map_surjective
        (deckTowerProjection G f g hfg hg)
        (deckTowerProjection_surjective G f g hfg hg)⟩
  have hsquare₁ : (r X Z (f ≫ g) hfg).toAdditiveLeft.comp iB =
      (towerNormQuotientPush G A f g).comp (r X Y f hf).toAdditiveLeft := by
    ext ε
    change Multiplicative.toAdd
      (r X Z (f ≫ g) hfg
        (Abelianization.of (deckTowerIncl G f g ε))) =
      towerNormQuotientPush G A f g
        (Multiplicative.toAdd
          (r X Y f hf (Abelianization.of ε)))
    exact congrArg Multiplicative.toAdd
      (reciprocityFamily_tower_compatibility G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr f g hf hfg x ε).symm
  have hsquare₂ : (r Y Z g hg).toAdditiveLeft.comp pB =
      (towerNormQuotientProjection G A f g).comp
        (r X Z (f ≫ g) hfg).toAdditiveLeft := by
    ext ε
    change Multiplicative.toAdd
      (r Y Z g hg
        (Abelianization.of (deckTowerProjection G f g hfg hg ε))) =
      towerNormQuotientProjection G A f g
        (Multiplicative.toAdd
          (r X Z (f ≫ g) hfg (Abelianization.of ε)))
    exact congrArg Multiplicative.toAdd
      (reciprocityFamily_generic_projection_square G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr f g hfg hg x ε).symm
  exact tower_reciprocity_bijective iB pB
    (towerNormQuotientPush G A f g)
    (towerNormQuotientProjection G A f g)
    (r X Y f hf).toAdditiveLeft
    (r X Z (f ≫ g) hfg).toAdditiveLeft
    (r Y Z g hg).toAdditiveLeft
    hrow.1 (towerNormQuotient_exact G A f g) hrow.2
    hiC hleft hright hsquare₁ hsquare₂

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline39

/- Inlined, preserving attribution, from .workspace/tmp/NT0318ActualHyp18Exponent.lean. -/
section NT0318Inline40

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Hyp18 bounds the exponent of the norm quotient by the fiber degree. -/
theorem normQuotient_nsmul_fiber_degree_eq_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (A : GModulation G)
    (v : GModulationHom G A Zmod)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (y : Y.carrier)
    (q : A.obj Y ⧸ (A.push f).range) :
    Nat.card {a : X.carrier // f.1 a = y} • q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | _ b =>
    obtain ⟨a, ha⟩ := (h18.2 X Y f hf y b)
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨a, ha⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline40

/- Inlined, preserving attribution, from .workspace/tmp/NT0318DegreeOneBase.lean. -/
section NT0318Inline41

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A Galois cover with a singleton fiber has a trivial deck group. -/
theorem deck_subsingleton_of_fiber_card_one
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hcard : Nat.card {a : X.carrier // f.1 a = f.1 x} = 1) :
    Subsingleton ↥(deck G f) := by
  have hsub : Subsingleton {a : X.carrier // f.1 a = f.1 x} :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  constructor
  intro ε η
  apply Subtype.ext
  apply Equiv.ext
  intro a
  obtain ⟨σ, hσ⟩ := hf.1.2 x a
  have hεx : ε.1 x = x := by
    have h := Subsingleton.elim
      (⟨ε.1 x, ε.2.2 x⟩ : {a : X.carrier // f.1 a = f.1 x})
      (⟨x, rfl⟩ : {a : X.carrier // f.1 a = f.1 x})
    exact congrArg Subtype.val h
  have hηx : η.1 x = x := by
    have h := Subsingleton.elim
      (⟨η.1 x, η.2.2 x⟩ : {a : X.carrier // f.1 a = f.1 x})
      (⟨x, rfl⟩ : {a : X.carrier // f.1 a = f.1 x})
    exact congrArg Subtype.val h
  calc
    ε.1 a = ε.1 (σ • x) := congrArg ε.1 hσ.symm
    _ = σ • ε.1 x := ε.2.1 σ x
    _ = σ • η.1 x := by rw [hεx, hηx]
    _ = η.1 (σ • x) := (η.2.1 σ x).symm
    _ = η.1 a := congrArg η.1 hσ

/-- The degree-one case of the supplied reciprocity family. -/
theorem reciprocityFamily_bijective_of_fiber_card_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (A : GModulation G)
    (v : GModulationHom G A Zmod)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hcard : Nat.card {a : X.carrier // f.1 a = f.1 x} = 1)
    (r : Abelianization ↥(deck G f) →*
      Multiplicative (A.obj Y ⧸ (A.push f).range)) :
    Function.Bijective r := by
  letI : Subsingleton ↥(deck G f) :=
    deck_subsingleton_of_fiber_card_one G f hf x hcard
  haveI : Subsingleton (Abelianization ↥(deck G f)) := by
    constructor
    intro a b
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b => rw [Subsingleton.elim a b]
  have hqzero (q : A.obj Y ⧸ (A.push f).range) : q = 0 := by
    have h := normQuotient_nsmul_fiber_degree_eq_zero G d hd Zmod A v h18
      f hf (f.1 x) q
    rw [hcard, one_nsmul] at h
    exact h
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · intro y
    refine ⟨1, ?_⟩
    change Multiplicative.toAdd (r 1) = Multiplicative.toAdd y
    have h := hqzero (Multiplicative.toAdd y)
    have h1 := hqzero (Multiplicative.toAdd (r 1))
    exact h1.trans h.symm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline41

/- Inlined, preserving attribution, from .workspace/tmp/NT0318AbelianFullBijectivity.lean. -/
section NT0318Inline42

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem reciprocityFamily_abelian_bijective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    (hprime : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f)
      (y : Y.carrier), Nat.Prime (Nat.card {a : X.carrier // f.1 a = y}) →
      Function.Bijective (r X Y f hf)) :
    ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      (∀ e₁ e₂ : ↥(deck G f), e₁ * e₂ = e₂ * e₁) →
        Function.Bijective (r X Y f hf) := by
  have main : ∀ n : ℕ, ∀ (X Y : BSet G) (f : X ⟶ Y)
      (hf : IsGaloisMap G f) (x : X.carrier),
      Nat.card {a : X.carrier // f.1 a = f.1 x} = n →
      (∀ e₁ e₂ : ↥(deck G f), e₁ * e₂ = e₂ * e₁) →
      Function.Bijective (r X Y f hf) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X Y f hf x hcard hcomm
      by_cases hone : n = 1
      · apply reciprocityFamily_bijective_of_fiber_card_one G d hd
          Zmod A v h18 f hf x
        exact hcard.trans hone
      by_cases hpn : Nat.Prime n
      · apply hprime X Y f hf (f.1 x)
        rw [hcard]
        exact hpn
      have hdegree : Nat.card {a : X.carrier // f.1 a = f.1 x} ≠ 1 := by
        rw [hcard]
        exact hone
      have hcomposite : ¬ Nat.Prime
          (Nat.card {a : X.carrier // f.1 a = f.1 x}) := by
        rw [hcard]
        exact hpn
      obtain ⟨Z, q, g, hfac, hq, hg, hgp, hqdeg, hgdeg⟩ :=
        abelian_proper_prime_quotient_tower G f hf hcomm x hdegree hcomposite
      have hfg : IsGaloisMap G (q ≫ g) := by rw [hfac]; exact hf
      have hcommfg : ∀ e₁ e₂ : ↥(deck G (q ≫ g)), e₁ * e₂ = e₂ * e₁ := by
        rw [hfac]
        exact hcomm
      letI : CommGroup ↥(deck G (q ≫ g)) := ⟨hcommfg⟩
      letI : CommGroup ↥(deck G q) :=
        MonoidHom.commGroupOfInjective (deckTowerIncl G q g)
          (deckTowerIncl_injective G q g)
      have hleft : Function.Bijective (r X Z q hq) :=
        ih _ (by rw [← hcard]; exact hqdeg) X Z q hq x rfl
          (fun _ _ => mul_comm _ _)
      have hright : Function.Bijective (r Z Y g hg) :=
        hprime Z Y g hg (g.1 (q.1 x)) hgp
      letI : IsCyclic ↥(deck G g) := by
        have hc : Nat.Prime (Nat.card ↥(deck G g)) := by
          rw [deck_card_eq_fiber_card G g hg (q.1 x)]
          exact hgp
        letI : Fact (Nat.Prime (Nat.card ↥(deck G g))) := ⟨hc⟩
        exact isCyclic_of_prime_card (p := Nat.card ↥(deck G g)) rfl
      obtain ⟨σ, hσ⟩ := finiteCyclicDeck_generator G g
      have htotal := abelian_tower_actual_bijective_upper_cyclic G d hd
        hd_cont hd_surj Zmod ιZ hZ A v hv h19 r hr q g hq hg hfg
        hcommfg σ hσ hleft hright
      cases hfac
      exact htotal
  intro X Y f hf hcomm
  let x : X.carrier := Classical.choice hf.1.1
  exact main _ X Y f hf x rfl hcomm

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline42

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianDeckAbelianization.lean. -/
section NT0318Inline43

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem abelianization_map_bijective_of_ker_commutator
    {D E : Type*} [Group D] [Group E]
    (p : D →* E) (hp : Function.Surjective p)
    (hker : p.ker = commutator D) :
    Function.Bijective (Abelianization.map p) := by
  have hEcomm : commutator E = ⊥ := by
    have hc := map_commutator_eq D p
    have hrange : p.range = ⊤ := MonoidHom.range_eq_top.mpr hp
    rw [hrange] at hc
    have hmap : (commutator D).map p = ⊥ := by
      rw [← hker]
      apply le_antisymm
      · rintro e ⟨d, hd, rfl⟩
        exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hd)
      · exact bot_le
    rw [hmap] at hc
    simpa only [commutator_def] using hc.symm
  constructor
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b =>
        apply QuotientGroup.eq.mpr
        have hq : Abelianization.of (p a) = Abelianization.of (p b) := hab
        have hc : p (a⁻¹ * b) ∈ commutator E := by
          rw [map_mul, map_inv]
          exact QuotientGroup.leftRel_apply.mp
            (Quotient.exact hq)
        rw [hEcomm] at hc
        have hkerab : a⁻¹ * b ∈ p.ker := by
          exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp hc)
        rw [hker] at hkerab
        exact hkerab
  · intro y
    induction y using QuotientGroup.induction_on with
    | _ e =>
      obtain ⟨d, rfl⟩ := hp e
      exact ⟨Abelianization.of d, rfl⟩

theorem maximalAbelianDeckProjection_abelianization_bijective
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    Function.Bijective
      (Abelianization.map (maximalAbelianDeckProjection G f hf x)) :=
  abelianization_map_bijective_of_ker_commutator
    (maximalAbelianDeckProjection G f hf x)
    (maximalAbelianDeckProjection_surjective G f hf x)
    (maximalAbelianDeckProjection_ker G f hf x)

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline43

/- Inlined, preserving attribution, from .workspace/tmp/NT0318CyclicFullBijectivity.lean. -/
section NT0318Inline44

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The supplied reciprocity family is bijective for every cyclic Galois
cover. This is strong induction on the actual fiber degree. -/
theorem reciprocityFamily_cyclic_bijective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    (hprime : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f)
      (y : Y.carrier), Nat.Prime (Nat.card {a : X.carrier // f.1 a = y}) →
      Function.Bijective (r X Y f hf)) :
    ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsCyclic ↥(deck G f) → Function.Bijective (r X Y f hf) := by
  classical
  have main : ∀ n : ℕ, ∀ (X Y : BSet G) (f : X ⟶ Y)
      (hf : IsGaloisMap G f) (x : X.carrier),
      Nat.card {a : X.carrier // f.1 a = f.1 x} = n →
      IsCyclic ↥(deck G f) → Function.Bijective (r X Y f hf) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X Y f hf x hcard hcyc
      letI : IsCyclic ↥(deck G f) := hcyc
      by_cases hone : n = 1
      · apply reciprocityFamily_bijective_of_fiber_card_one G d hd
          Zmod A v h18 f hf x
        exact hcard.trans hone
      by_cases hpn : Nat.Prime n
      · apply hprime X Y f hf (f.1 x)
        rw [hcard]
        exact hpn
      have hdegree : Nat.card {a : X.carrier // f.1 a = f.1 x} ≠ 1 := by
        rw [hcard]
        exact hone
      have hcomposite : ¬ Nat.Prime
          (Nat.card {a : X.carrier // f.1 a = f.1 x}) := by
        rw [hcard]
        exact hpn
      obtain ⟨Z, q, g, hfac, hq, hg, hqdeg, hgdeg⟩ :=
        cyclic_proper_tower G f hf x hdegree hcomposite
      have hfg : IsGaloisMap G (q ≫ g) := by rw [hfac]; exact hf
      haveI : IsCyclic ↥(deck G (q ≫ g)) := by rw [hfac]; exact hcyc
      obtain ⟨hcycq, hcycg⟩ := cyclic_deck_tower G q g hfg hg
      have hleft : Function.Bijective (r X Z q hq) :=
        ih _ (by rw [← hcard]; exact hqdeg) X Z q hq x rfl hcycq
      have hright : Function.Bijective (r Z Y g hg) :=
        ih _ (by rw [← hcard]; exact hgdeg) Z Y g hg (q.1 x) rfl hcycg
      have htotal := cyclic_tower_actual_bijective G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv h19 r hr q g hq hg hfg hleft hright
      cases hfac
      exact htotal
  intro X Y f hf hcyc
  let x : X.carrier := Classical.choice hf.1.1
  exact main _ X Y f hf x rfl hcyc

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline44

/- Inlined, preserving attribution, from .workspace/tmp/NT0318GaloisFirstTower.lean. -/
section NT0318Inline45

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A map occurring first in a Galois tower is Galois if its target is
connected. -/
theorem galois_first_of_galois_composite
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hY : IsConn G Y) :
    IsGaloisMap G f := by
  refine ⟨hfg.1, hY, ?_⟩
  intro a b hab
  obtain ⟨ε, hε, hεab⟩ := hfg.2.2 a b (by
    change g.1 (f.1 a) = g.1 (f.1 b)
    rw [hab])
  have hpres : ∀ c : X.carrier, f.1 (ε c) = f.1 c := by
    intro c
    obtain ⟨σ, hσ⟩ := hfg.1.2 a c
    rw [← hσ, hε.1 σ a, f.2, hεab, ← hab, f.2]
  exact ⟨ε, ⟨hε.1, hpres⟩, hεab⟩

theorem maximalAbelianFirstMap_isGalois
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    IsGaloisMap G (maximalAbelianFirstMap G f hf x) := by
  apply galois_first_of_galois_composite G
    (maximalAbelianFirstMap G f hf x)
    (maximalAbelianSecondMap G f x)
  · rw [maximalAbelianIntermediate_factor G f hf x]
    exact hf
  · exact quotientConnected G _ _

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline45

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianProjectionSquare.lean. -/
section NT0318Inline46

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem maximalAbelianDeckProjection_point
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (ε : ↥(deck G f)) :
    ((maximalAbelianDeckProjection G f hf x ε).1
      (QuotientGroup.mk (1 : G) :
        (maximalAbelianIntermediate G f x).carrier)) =
      (maximalAbelianFirstMap G f hf x).1 (ε.1 x) := by
  let J := MulAction.stabilizer G (f.1 x)
  let H := MulAction.stabilizer G x
  let K := maximalAbelianIntermediateSubgroup G f x
  letI : (H.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  obtain ⟨j, hj⟩ := (pointedDeckEquiv G f hf x).surjective ε
  induction j using QuotientGroup.induction_on with
  | _ j =>
    subst ε
    unfold maximalAbelianDeckProjection actualDeckMaxAbelianProjection
    simp only [MonoidHom.comp_apply]
    change ((pointedSecondDeckEquiv G f hf x
      (maximalAbelianStabilizerProjection G f hf x
        ((pointedDeckEquiv G f hf x).symm
          (pointedDeckEquiv G f hf x (QuotientGroup.mk j))))).1
          (QuotientGroup.mk (1 : G))) = _
    rw [MulEquiv.symm_apply_apply]
    rw [pointedDeckEquiv_mk_apply]
    have hproj : maximalAbelianStabilizerProjection G f hf x
        (QuotientGroup.mk j) = QuotientGroup.mk j := by
      simp [maximalAbelianStabilizerProjection]
      exact congrArg QuotientGroup.mk (Subtype.ext rfl)
    rw [hproj, pointedSecondDeckEquiv_mk_apply]
    change (j : G)⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ K) =
      (maximalAbelianFirstMap G f hf x).1 ((j : G)⁻¹ • x)
    have hbase : (maximalAbelianFirstMap G f hf x).1 x =
        (QuotientGroup.mk (1 : G) : G ⧸ K) := by
      change QuotientGroup.mk (Classical.choose (hf.1.2 x x)) =
        QuotientGroup.mk (1 : G)
      have hc := Classical.choose_spec (hf.1.2 x x)
      apply QuotientGroup.eq.mpr
      apply (maximalAbelianIntermediate_bounds G f x).1
      change (Classical.choose (hf.1.2 x x))⁻¹ * (1 : G) ∈
        MulAction.stabilizer G x
      change ((Classical.choose (hf.1.2 x x))⁻¹ * (1 : G)) • x = x
      simpa using (congrArg
        ((Classical.choose (hf.1.2 x x))⁻¹ • ·) hc).symm
    calc
      (j : G)⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ K) =
          (j : G)⁻¹ • (maximalAbelianFirstMap G f hf x).1 x :=
        congrArg _ hbase.symm
      _ = (maximalAbelianFirstMap G f hf x).1 ((j : G)⁻¹ • x) :=
        ((maximalAbelianFirstMap G f hf x).2 (j : G)⁻¹ x).symm

/-- The right reciprocity square for the actual maximal abelian intermediate
of a Galois cover. -/
theorem reciprocityFamily_maximalAbelian_projection_square
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hcomp : IsGaloisMap G
      (maximalAbelianFirstMap G f hf x ≫ maximalAbelianSecondMap G f x))
    (ε : ↥(deck G
      (maximalAbelianFirstMap G f hf x ≫ maximalAbelianSecondMap G f x)))
    (εf : ↥(deck G f)) (hε : ε.1 = εf.1) :
    let a := maximalAbelianFirstMap G f hf x
    let b := maximalAbelianSecondMap G f x
    let hb := maximalAbelianSecondMap_isGalois G f hf x
    Multiplicative.ofAdd (towerNormQuotientProjection G A a b
      (Multiplicative.toAdd
        (r X Y (a ≫ b) hcomp (Abelianization.of ε)))) =
      r (maximalAbelianIntermediate G f x) Y b hb
        (Abelianization.of (maximalAbelianDeckProjection G f hf x εf)) := by
  dsimp
  have hbase : (maximalAbelianFirstMap G f hf x).1 x =
      (QuotientGroup.mk (1 : G) :
        (maximalAbelianIntermediate G f x).carrier) := by
    change QuotientGroup.mk (Classical.choose (hf.1.2 x x)) =
      QuotientGroup.mk (1 : G)
    have hc := Classical.choose_spec (hf.1.2 x x)
    apply QuotientGroup.eq.mpr
    apply (maximalAbelianIntermediate_bounds G f x).1
    change ((Classical.choose (hf.1.2 x x))⁻¹ * (1 : G)) • x = x
    simpa using (congrArg
      ((Classical.choose (hf.1.2 x x))⁻¹ • ·) hc).symm
  have hmain := reciprocityFamily_projection_compatibility_of_deck G d hd
    hd_cont hd_surj Zmod ιZ hZ A v hv
    r hr (maximalAbelianFirstMap G f hf x)
    (maximalAbelianSecondMap G f x)
    hcomp
    (maximalAbelianSecondMap_isGalois G f hf x)
    x ε (maximalAbelianDeckProjection G f hf x εf)
    (by rw [hbase, maximalAbelianDeckProjection_point G f hf x εf, hε])
  exact hmain

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline46

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianKernelStep.lean. -/
section NT0318Inline47

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deck_commutator_transport
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (ε : ↥(deck G f)) (hε : ε ∈ commutator ↥(deck G f)) :
    (h ▸ ε) ∈ commutator ↥(deck G g) := by
  cases h
  exact hε

theorem deck_transport_val
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (ε : ↥(deck G f)) :
    (h ▸ ε).1 = ε.1 := by
  cases h
  rfl

theorem maximalAbelian_incl_mem_commutator
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (ε : ↥(deck G (maximalAbelianFirstMap G f hf x)))
    (εf : ↥(deck G f)) (hε : εf.1 = ε.1) :
    εf ∈ commutator ↥(deck G f) := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hpoint : (maximalAbelianDeckProjection G f hf x
      εf).1
      (QuotientGroup.mk 1 : (maximalAbelianIntermediate G f x).carrier) =
      (1 : ↥(deck G b)).1
        (QuotientGroup.mk 1 : (maximalAbelianIntermediate G f x).carrier) := by
    rw [maximalAbelianDeckProjection_point]
    have hεfix := ε.2.2 x
    rw [hε]
    change a.1 (ε.1 x) = _
    rw [hεfix]
    exact intermediatePointMor_apply_base G hf.1 x
      (maximalAbelianIntermediateSubgroup G f x)
      (maximalAbelianIntermediate_bounds G f x).1
      (maximalAbelianIntermediate_isOpen G f x)
  have hproj : maximalAbelianDeckProjection G f hf x
      εf = 1 := by
    apply Subtype.ext
    ext z
    obtain ⟨s, hs⟩ := (quotientConnected G
      (maximalAbelianIntermediateSubgroup G f x)
      (maximalAbelianIntermediate_isOpen G f x)).2
      (QuotientGroup.mk 1) z
    calc
      _ = s • (maximalAbelianDeckProjection G f hf x εf).1
          (QuotientGroup.mk 1) := by
        rw [← hs]
        exact (maximalAbelianDeckProjection G f hf x εf).2.1 s _
      _ = s • (1 : ↥(deck G b)).1 (QuotientGroup.mk 1) := congrArg _ hpoint
      _ = _ := by rw [← hs]; rfl
  rw [← maximalAbelianDeckProjection_ker G f hf x]
  exact MonoidHom.mem_ker.mpr hproj

theorem maximalAbelian_normPush_eq_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hsurj : Function.Surjective
      (r X (maximalAbelianIntermediate G f x)
        (maximalAbelianFirstMap G f hf x)
        (maximalAbelianFirstMap_isGalois G f hf x))) :
    ∀ q : A.obj (maximalAbelianIntermediate G f x) ⧸
      (A.push (maximalAbelianFirstMap G f hf x)).range,
      towerNormQuotientPush G A
        (maximalAbelianFirstMap G f hf x)
        (maximalAbelianSecondMap G f x) q = 0 := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  let ha := maximalAbelianFirstMap_isGalois G f hf x
  have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  have hab : IsGaloisMap G (a ≫ b) := by rw [hfac]; exact hf
  intro q
  obtain ⟨α, hα⟩ := hsurj (Multiplicative.ofAdd q)
  induction α using QuotientGroup.induction_on with
  | _ ε =>
    have hq : Multiplicative.toAdd
        (r X (maximalAbelianIntermediate G f x) a ha
          (Abelianization.of ε)) = q := congrArg Multiplicative.toAdd hα
    have hcom : deckTowerIncl G a b ε ∈
        commutator ↥(deck G (a ≫ b)) := by
      let εf : ↥(deck G f) := ⟨ε.1, ε.2.1, by
        intro z
        have h := ε.2.2 z
        have hfun : (a ≫ b).1 = f.1 := congrArg Subtype.val hfac
        calc
          f.1 (ε.1 z) = (a ≫ b).1 (ε.1 z) := congrArg (fun t => t (ε.1 z)) hfun.symm
          _ = (a ≫ b).1 z := congrArg b.1 h
          _ = f.1 z := congrArg (fun t => t z) hfun⟩
      have hεf : εf.1 = ε.1 := rfl
      have hc := maximalAbelian_incl_mem_commutator G f hf x ε εf hεf
      let εc : ↥(deck G (a ≫ b)) := hfac.symm ▸ εf
      have hcc : εc ∈ commutator ↥(deck G (a ≫ b)) :=
        deck_commutator_transport G hfac.symm εf hc
      have heq : εc = deckTowerIncl G a b ε := by
        apply Subtype.ext
        exact (deck_transport_val G hfac.symm εf).trans hεf
      simpa only [heq] using hcc
    have habone : Abelianization.of (deckTowerIncl G a b ε) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [Abelianization.ker_of]
      exact hcom
    rw [← hq]
    have hsquare := reciprocityFamily_tower_compatibility G d hd
      hd_cont hd_surj Zmod ιZ hZ A v hv r hr a b ha hab x ε
    rw [habone, map_one] at hsquare
    exact congrArg Multiplicative.toAdd hsquare

theorem maximalAbelian_normProjection_injective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hsurj : Function.Surjective
      (r X (maximalAbelianIntermediate G f x)
        (maximalAbelianFirstMap G f hf x)
        (maximalAbelianFirstMap_isGalois G f hf x))) :
    Function.Injective (towerNormQuotientProjection G A
      (maximalAbelianFirstMap G f hf x)
      (maximalAbelianSecondMap G f x)) := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hzero := maximalAbelian_normPush_eq_zero G d hd hd_cont hd_surj
    Zmod ιZ hZ A v hv r hr f hf x hsurj
  have hexact := towerNormQuotient_exact G A a b
  intro q₁ q₂ hq
  have hker : towerNormQuotientProjection G A a b (q₁ - q₂) = 0 := by
    rw [map_sub, hq, sub_self]
  obtain ⟨c, hc⟩ := (hexact (q₁ - q₂)).1 hker
  have hqzero : q₁ - q₂ = 0 := by rw [← hc, hzero c]
  exact sub_eq_zero.mp hqzero

noncomputable def maximalAbelianNormProjection
    (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    (A.obj Y ⧸ (A.push f).range) →+
      (A.obj Y ⧸
        (A.push (maximalAbelianSecondMap G f x)).range) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    intro z hz
    obtain ⟨u, rfl⟩ := hz
    let a := maximalAbelianFirstMap G f hf x
    let b := maximalAbelianSecondMap G f x
    refine ⟨A.push a u, ?_⟩
    have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
    have hpush : A.push f = A.push (a ≫ b) :=
      congrArg (fun t : X ⟶ Y => A.push t) hfac.symm
    rw [hpush, A.push_comp]
    rfl)

@[simp] theorem maximalAbelianNormProjection_mk
    (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (z : A.obj Y) :
    maximalAbelianNormProjection G A f hf x (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk z := rfl

theorem maximalAbelianNormProjection_bijective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hsurj : Function.Surjective
      (r X (maximalAbelianIntermediate G f x)
        (maximalAbelianFirstMap G f hf x)
        (maximalAbelianFirstMap_isGalois G f hf x))) :
    Function.Bijective (maximalAbelianNormProjection G A f hf x) := by
  have hzero := maximalAbelian_normPush_eq_zero G d hd hd_cont hd_surj
    Zmod ιZ hZ A v hv r hr f hf x hsurj
  constructor
  · intro q₁ q₂ heq
    induction q₁ using QuotientAddGroup.induction_on with
    | _ z₁ =>
      induction q₂ using QuotientAddGroup.induction_on with
      | _ z₂ =>
        rw [maximalAbelianNormProjection_mk,
          maximalAbelianNormProjection_mk] at heq
        have hdiff : z₁ - z₂ ∈
            (A.push (maximalAbelianSecondMap G f x)).range := by
          exact QuotientAddGroup.eq_iff_sub_mem.mp heq
        obtain ⟨c, hc⟩ := hdiff
        have hfac := maximalAbelianIntermediate_factor G f hf x
        have hzero' := hzero (QuotientAddGroup.mk c)
        change QuotientAddGroup.mk
          (A.push (maximalAbelianSecondMap G f x) c) = 0 at hzero'
        have hpush : A.push f =
            A.push (maximalAbelianFirstMap G f hf x ≫
              maximalAbelianSecondMap G f x) :=
          congrArg (fun t : X ⟶ Y => A.push t) hfac.symm
        rw [hpush]
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        simpa [hc] using (QuotientAddGroup.eq_zero_iff _).1 hzero'
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | _ z => exact ⟨QuotientAddGroup.mk z, rfl⟩

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19






end NT0318Inline47

/- Inlined, preserving attribution, from .workspace/tmp/NT0318ReciprocityCast.lean. -/
section NT0318Inline48

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem reciprocity_eval_transport
    (A : GModulation G)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (ε : ↥(deck G f)) :
    (h ▸ (r X Y f hf (Abelianization.of ε))) =
      r X Y g hg (Abelianization.of (h ▸ ε)) := by
  cases h
  rfl

theorem normQuotient_transport_val
    (A : GModulation G)
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (q : A.obj Y ⧸ (A.push f).range) :
    (h ▸ q) = q := by
  cases h
  rfl

theorem reciprocity_bijective_transport
    (A : GModulation G)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (hf : IsGaloisMap G f) (hg : IsGaloisMap G g)
    (hbij : Function.Bijective (r X Y f hf)) :
    Function.Bijective (r X Y g hg) := by
  cases h
  exact hbij

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline48

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianDiagram.lean. -/
section NT0318Inline49

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The maximal abelian deck projection is an isomorphism. If the reciprocity
square commutes and the upper map is bijective, bijectivity for the full cover
amounts exactly to injectivity of the norm quotient projection. -/
theorem maximalAbelian_reciprocity_bijective_iff_normProjection_injective
    (A : GModulation G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    {B C : Type*} [Group B] [Group C]
    (rfull : B →* Multiplicative
      (A.obj Z ⧸ (A.push (f ≫ g)).range))
    (rupper : C →* Multiplicative
      (A.obj Z ⧸ (A.push g).range))
    (p : B →* C) (hp : Function.Bijective p)
    (hr : Function.Bijective rupper)
    (hsq : ∀ b : B,
      Multiplicative.ofAdd (towerNormQuotientProjection G A f g
        (Multiplicative.toAdd (rfull b))) = rupper (p b)) :
    Function.Bijective rfull ↔
      Function.Injective (towerNormQuotientProjection G A f g) := by
  constructor
  · intro hfull
    intro a b hab
    obtain ⟨a', ha'⟩ := hfull.2 (Multiplicative.ofAdd a)
    obtain ⟨b', hb'⟩ := hfull.2 (Multiplicative.ofAdd b)
    have hpa : rupper (p a') = Multiplicative.ofAdd
        (towerNormQuotientProjection G A f g a) := by
      rw [← hsq, ha']
      rfl
    have hpb : rupper (p b') = Multiplicative.ofAdd
        (towerNormQuotientProjection G A f g b) := by
      rw [← hsq, hb']
      rfl
    have hpab : p a' = p b' := hr.1 (by rw [hpa, hpb, hab])
    have hab' : a' = b' := hp.1 hpab
    calc
      a = Multiplicative.toAdd (rfull a') := by rw [ha']; rfl
      _ = Multiplicative.toAdd (rfull b') := by rw [hab']
      _ = b := by rw [hb']; rfl
  · intro hproj
    constructor
    · intro a b hab
      apply hp.1
      apply hr.1
      rw [← hsq, ← hsq, hab]
    · intro q
      obtain ⟨c, hc⟩ := hr.2
        (Multiplicative.ofAdd
          (towerNormQuotientProjection G A f g
            (Multiplicative.toAdd q)))
      obtain ⟨b, hb⟩ := hp.2 c
      refine ⟨b, ?_⟩
      apply hproj
      change towerNormQuotientProjection G A f g
        (Multiplicative.toAdd (rfull b)) =
        towerNormQuotientProjection G A f g
          (Multiplicative.toAdd q)
      have hmul : Multiplicative.ofAdd
          (towerNormQuotientProjection G A f g
            (Multiplicative.toAdd (rfull b))) =
          Multiplicative.ofAdd
            (towerNormQuotientProjection G A f g
              (Multiplicative.toAdd q)) := by
        rw [hsq, hb, hc]
      exact congrArg Multiplicative.toAdd hmul

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline49

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianProjectionEq.lean. -/
section NT0318Inline50

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def deckEquivOfCoverEq
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g) :
    ↥(deck G f) ≃* ↥(deck G g) := by
  cases h
  exact MulEquiv.refl _

theorem deckEquivOfCoverEq_apply
    {X Y : BSet G} {f g : X ⟶ Y} (h : f = g)
    (ε : ↥(deck G f)) : deckEquivOfCoverEq G h ε = h ▸ ε := by
  cases h
  rfl

theorem maximalAbelian_genericDeckProjection_eq
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    let a := maximalAbelianFirstMap G f hf x
    let b := maximalAbelianSecondMap G f x
    let hcomp : IsGaloisMap G (a ≫ b) := by
      rw [maximalAbelianIntermediate_factor G f hf x]
      exact hf
    let hb := maximalAbelianSecondMap_isGalois G f hf x
    ∀ ε : ↥(deck G f),
      deckTowerProjection G a b hcomp hb
        ((maximalAbelianIntermediate_factor G f hf x).symm ▸ ε) =
      maximalAbelianDeckProjection G f hf x ε := by
  dsimp
  intro ε
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  let hcomp : IsGaloisMap G (a ≫ b) := by
    rw [maximalAbelianIntermediate_factor G f hf x]
    exact hf
  let hb := maximalAbelianSecondMap_isGalois G f hf x
  let εc : ↥(deck G (a ≫ b)) :=
    (maximalAbelianIntermediate_factor G f hf x).symm ▸ ε
  have hεval : εc.1 = ε.1 :=
    deck_transport_val G (maximalAbelianIntermediate_factor G f hf x).symm ε
  apply Subtype.ext
  ext z
  let K := maximalAbelianIntermediateSubgroup G f x
  have hZconn := quotientConnected G K (maximalAbelianIntermediate_isOpen G f x)
  obtain ⟨s, hs⟩ := hZconn.2 (QuotientGroup.mk 1) z
  rw [← hs]
  have hbase : a.1 x = (QuotientGroup.mk 1 : G ⧸ K) :=
    intermediatePointMor_apply_base G hf.1 x K
      (maximalAbelianIntermediate_bounds G f x).1
      (maximalAbelianIntermediate_isOpen G f x)
  have hpointL :
      (deckTowerProjection G a b hcomp hb εc).1
        (QuotientGroup.mk 1 : G ⧸ K) = a.1 (ε.1 x) := by
    rw [← hbase, deckTowerProjection_apply, hεval]
  have hpointR :
      (maximalAbelianDeckProjection G f hf x ε).1
        (QuotientGroup.mk 1 : G ⧸ K) = a.1 (ε.1 x) :=
    maximalAbelianDeckProjection_point G f hf x ε
  calc
    (deckTowerProjection G a b hcomp hb εc).1
        (s • (QuotientGroup.mk 1 : G ⧸ K)) =
      s • (deckTowerProjection G a b hcomp hb εc).1
        (QuotientGroup.mk 1) :=
          (deckTowerProjection G a b hcomp hb εc).2.1 s _
    _ = s • (maximalAbelianDeckProjection G f hf x ε).1
        (QuotientGroup.mk 1) := by rw [hpointL, hpointR]
    _ = (maximalAbelianDeckProjection G f hf x ε).1
        (s • (QuotientGroup.mk 1 : G ⧸ K)) :=
          ((maximalAbelianDeckProjection G f hf x ε).2.1 s _).symm

theorem maximalAbelian_genericDeckProjection_bijective
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    let a := maximalAbelianFirstMap G f hf x
    let b := maximalAbelianSecondMap G f x
    let hcomp : IsGaloisMap G (a ≫ b) := by
      rw [maximalAbelianIntermediate_factor G f hf x]
      exact hf
    let hb := maximalAbelianSecondMap_isGalois G f hf x
    Function.Bijective
      (Abelianization.map (deckTowerProjection G a b hcomp hb)) := by
  dsimp
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  let hcomp : IsGaloisMap G (a ≫ b) := by rw [hfac]; exact hf
  let hb := maximalAbelianSecondMap_isGalois G f hf x
  let c := deckEquivOfCoverEq G hfac.symm
  have heq : (deckTowerProjection G a b hcomp hb).comp c.toMonoidHom =
      maximalAbelianDeckProjection G f hf x := by
    apply MonoidHom.ext
    intro ε
    change deckTowerProjection G a b hcomp hb (c ε) =
      maximalAbelianDeckProjection G f hf x ε
    rw [deckEquivOfCoverEq_apply]
    exact maximalAbelian_genericDeckProjection_eq G f hf x ε
  have hpc := maximalAbelianDeckProjection_abelianization_bijective G f hf x
  have hcc : Function.Bijective (Abelianization.map c.toMonoidHom) := by
    exact (c.abelianizationCongr).bijective
  have hcompBij : Function.Bijective
      (Abelianization.map ((deckTowerProjection G a b hcomp hb).comp c.toMonoidHom)) := by
    rw [heq]
    exact hpc
  have hfun : Abelianization.map
      ((deckTowerProjection G a b hcomp hb).comp c.toMonoidHom) =
      (Abelianization.map (deckTowerProjection G a b hcomp hb)).comp
        (Abelianization.map c.toMonoidHom) :=
    (Abelianization.map_comp c.toMonoidHom
      (deckTowerProjection G a b hcomp hb)).symm
  rw [hfun] at hcompBij
  exact ⟨fun u v huv => by
      obtain ⟨u', hu'⟩ := hcc.2 u
      obtain ⟨v', hv'⟩ := hcc.2 v
      have he : u' = v' := hcompBij.1 (by
        change (Abelianization.map (deckTowerProjection G a b hcomp hb))
          ((Abelianization.map c.toMonoidHom) u') =
          (Abelianization.map (deckTowerProjection G a b hcomp hb))
            ((Abelianization.map c.toMonoidHom) v')
        rw [hu', hv']
        exact huv)
      rw [← hu', ← hv', he],
    fun y => by
      obtain ⟨z, hz⟩ := hcompBij.2 y
      exact ⟨Abelianization.map c.toMonoidHom z, hz⟩⟩


end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19




end NT0318Inline50

/- Inlined, preserving attribution, from .workspace/tmp/NT0318MaxAbelianReduction.lean. -/
section NT0318Inline51

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem maximalAbelian_reciprocity_reduction
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier)
    (hlower : Function.Surjective
      (r X (maximalAbelianIntermediate G f x)
        (maximalAbelianFirstMap G f hf x)
        (maximalAbelianFirstMap_isGalois G f hf x)))
    (hupper : Function.Bijective
      (r (maximalAbelianIntermediate G f x) Y
        (maximalAbelianSecondMap G f x)
        (maximalAbelianSecondMap_isGalois G f hf x))) :
    Function.Bijective (r X Y f hf) := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  let hb := maximalAbelianSecondMap_isGalois G f hf x
  have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  have hcomp : IsGaloisMap G (a ≫ b) := by rw [hfac]; exact hf
  have hp := maximalAbelian_genericDeckProjection_bijective G f hf x
  have hnorm := maximalAbelian_normProjection_injective G d hd hd_cont hd_surj
    Zmod ιZ hZ A v hv r hr f hf x hlower
  have hsq : ∀ ε : Abelianization ↥(deck G (a ≫ b)),
      Multiplicative.ofAdd (towerNormQuotientProjection G A a b
        (Multiplicative.toAdd (r X Y (a ≫ b) hcomp ε))) =
      r (maximalAbelianIntermediate G f x) Y b hb
        (Abelianization.map (deckTowerProjection G a b hcomp hb) ε) := by
    intro ε
    induction ε using QuotientGroup.induction_on with
    | _ ε =>
      exact reciprocityFamily_generic_projection_square G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr a b hcomp hb x ε
  have hwhole : Function.Bijective (r X Y (a ≫ b) hcomp) :=
    (maximalAbelian_reciprocity_bijective_iff_normProjection_injective G A a b
      (r X Y (a ≫ b) hcomp)
      (r (maximalAbelianIntermediate G f x) Y b hb)
      (Abelianization.map (deckTowerProjection G a b hcomp hb))
      hp hupper hsq).2 hnorm
  exact reciprocity_bijective_transport G A r hfac hcomp hf hwhole

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline51

/- Inlined, preserving attribution, from .workspace/tmp/NT0318SolvableBijectivity.lean. -/
section NT0318Inline52

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem maximalAbelianSecondMap_deck_comm
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    ∀ e₁ e₂ : ↥(deck G (maximalAbelianSecondMap G f x)),
      e₁ * e₂ = e₂ * e₁ := by
  let J := MulAction.stabilizer G (f.1 x)
  let K := maximalAbelianIntermediateSubgroup G f x
  letI : (K.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (maximalAbelianIntermediate_normalized G f hf x)
  let φ := pointedSecondDeckEquiv G f hf x
  intro e₁ e₂
  obtain ⟨a, rfl⟩ := φ.surjective e₁
  obtain ⟨b, rfl⟩ := φ.surjective e₂
  rw [← map_mul, ← map_mul]
  exact congrArg φ (maximalAbelianIntermediate_quotient_commutative G f hf x a b)

theorem maximalAbelianFirstMap_card_lt_of_solvable_noncomm
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hsolv : IsSolvable ↥(deck G f))
    (hnotcomm : ¬ ∀ e₁ e₂ : ↥(deck G f), e₁ * e₂ = e₂ * e₁) :
    Nat.card ↥(deck G (maximalAbelianFirstMap G f hf x)) <
      Nat.card ↥(deck G f) := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  have hnotSub : ¬ Subsingleton ↥(deck G f) := by
    intro hsub
    exact hnotcomm (fun _ _ => Subsingleton.elim _ _)
  letI : Nontrivial ↥(deck G f) := not_subsingleton_iff_nontrivial.mp hnotSub
  letI : IsSolvable ↥(deck G f) := hsolv
  have hcommProper : commutator ↥(deck G f) ≠ ⊤ :=
    (IsSolvable.commutator_lt_top_of_nontrivial ↥(deck G f)).ne
  have hcomm (ε : ↥(deck G a)) :
      deckTowerIncl G a b ε ∈ commutator ↥(deck G (a ≫ b)) := by
    -- The transport of this inclusion follows the argument in
    -- NT0318MaxAbelianKernelStep.maximalAbelian_normPush_eq_zero.
    let εf : ↥(deck G f) := ⟨ε.1, ε.2.1, by
      intro z
      have h := ε.2.2 z
      have hfun : (a ≫ b).1 = f.1 := congrArg Subtype.val hfac
      calc
        f.1 (ε.1 z) = (a ≫ b).1 (ε.1 z) :=
          congrArg (fun t => t (ε.1 z)) hfun.symm
        _ = (a ≫ b).1 z := congrArg b.1 h
        _ = f.1 z := congrArg (fun t => t z) hfun⟩
    have hc := maximalAbelian_incl_mem_commutator G f hf x ε εf rfl
    let εc : ↥(deck G (a ≫ b)) := hfac.symm ▸ εf
    have hcc : εc ∈ commutator ↥(deck G (a ≫ b)) :=
      deck_commutator_transport G hfac.symm εf hc
    have heq : εc = deckTowerIncl G a b ε := by
      apply Subtype.ext
      exact (deck_transport_val G hfac.symm εf)
    simpa only [heq] using hcc
  have hcommProper' : commutator ↥(deck G (a ≫ b)) ≠ ⊤ := by
    rw [hfac]
    exact hcommProper
  have hi : Function.Injective
      (fun ε : ↥(deck G a) =>
        (⟨deckTowerIncl G a b ε, hcomm ε⟩ :
          commutator ↥(deck G (a ≫ b)))) := by
    intro ε₁ ε₂ heq
    exact deckTowerIncl_injective G a b (congrArg Subtype.val heq)
  have hcard : Nat.card ↥(deck G a) ≤
      Nat.card (commutator ↥(deck G (a ≫ b))) :=
    Nat.card_le_card_of_injective _ hi
  have hlt := deck_subgroup_card_lt_of_ne_top G (a ≫ b)
    (commutator ↥(deck G (a ≫ b))) hcommProper'
  rw [hfac] at hcard
  rw [hfac] at hlt
  exact lt_of_le_of_lt hcard hlt

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline52

/- Inlined, preserving attribution, from .workspace/tmp/NT0318GlobalInjectivity.lean. -/
section NT0318Inline53

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The prime-degree hypothesis already makes the specified reciprocity
family injective for every finite Galois cover. Surjectivity is the only
remaining part of Exercise 19 for arbitrary deck groups. -/
theorem reciprocityFamily_injective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    (hprime : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f)
      (y : Y.carrier), Nat.Prime (Nat.card {a : X.carrier // f.1 a = y}) →
      Function.Bijective (r X Y f hf))
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) :
    Function.Injective (r X Y f hf) := by
  let x : X.carrier := Classical.choice hf.1.1
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hb : IsGaloisMap G b := maximalAbelianSecondMap_isGalois G f hf x
  have hfac : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  have hcomp : IsGaloisMap G (a ≫ b) := by rw [hfac]; exact hf
  have hupper : Function.Bijective
      (r (maximalAbelianIntermediate G f x) Y b hb) :=
    reciprocityFamily_abelian_bijective G d hd hd_cont hd_surj
      Zmod ιZ hZ A v hv h18 h19 r hr hprime
      (maximalAbelianIntermediate G f x) Y b hb
      (maximalAbelianSecondMap_deck_comm G f hf x)
  have hp : Function.Injective
      (Abelianization.map (deckTowerProjection G a b hcomp hb)) := by
    have hp' := maximalAbelian_genericDeckProjection_bijective G f hf x
    exact hp'.1
  have hsq : ∀ ε : Abelianization ↥(deck G (a ≫ b)),
      Multiplicative.ofAdd (towerNormQuotientProjection G A a b
        (Multiplicative.toAdd (r X Y (a ≫ b) hcomp ε))) =
      r (maximalAbelianIntermediate G f x) Y b hb
        (Abelianization.map (deckTowerProjection G a b hcomp hb) ε) := by
    intro ε
    induction ε using QuotientGroup.induction_on with
    | _ ε =>
      exact reciprocityFamily_generic_projection_square G d hd hd_cont hd_surj
        Zmod ιZ hZ A v hv r hr a b hcomp hb x ε
  have hfull : Function.Injective (r X Y (a ≫ b) hcomp) := by
    intro e₁ e₂ heq
    apply hp
    apply hupper.1
    calc
      r (maximalAbelianIntermediate G f x) Y b hb
          (Abelianization.map (deckTowerProjection G a b hcomp hb) e₁) =
        Multiplicative.ofAdd (towerNormQuotientProjection G A a b
          (Multiplicative.toAdd (r X Y (a ≫ b) hcomp e₁))) := (hsq e₁).symm
      _ = Multiplicative.ofAdd (towerNormQuotientProjection G A a b
          (Multiplicative.toAdd (r X Y (a ≫ b) hcomp e₂))) := by rw [heq]
      _ = r (maximalAbelianIntermediate G f x) Y b hb
          (Abelianization.map (deckTowerProjection G a b hcomp hb) e₂) := hsq e₂
  have transport {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
      (hf₁ : IsGaloisMap G f₁) (hf₂ : IsGaloisMap G f₂)
      (hi : Function.Injective (r X Y f₁ hf₁)) :
      Function.Injective (r X Y f₂ hf₂) := by
    cases h
    exact hi
  exact transport hfac hcomp hf hfull

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19



end NT0318Inline53



namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Comparable subgroups of the same positive finite index agree. -/
theorem subgroup_eq_of_le_index_eq {B : Type*} [AddCommGroup B]
    {H K : AddSubgroup B} (hle : H ≤ K) (heq : H.index = K.index)
    (hne : K.index ≠ 0) : H = K := by
  apply le_antisymm hle
  apply AddSubgroup.relIndex_eq_one.mp
  have hmul := AddSubgroup.relIndex_mul_index hle
  rw [heq] at hmul
  exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hne)
    (hmul.trans (one_mul K.index).symm)

/-- Hyp19All supplies an actual finite norm quotient at every Galois map. -/
theorem normQuotient_finite (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) :
    Finite (A.obj Y ⧸ (A.push f).range) := by
  apply Nat.finite_of_card_ne_zero
  rw [← AddSubgroup.index_eq_card, (h19 X Y f hf).1]
  exact Nat.card_pos.ne'

/-- Norms agree along a tower whenever its two deck abelianizations have
the same cardinality. This uses Hyp19All directly, with no reciprocity
surjectivity assumption. -/
theorem tower_norm_range_eq (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (hcard : Nat.card (Abelianization ↥(deck G (f ≫ g))) =
      Nat.card (Abelianization ↥(deck G g))) :
    (A.push (f ≫ g)).range = (A.push g).range := by
  apply subgroup_eq_of_le_index_eq
  · rw [A.push_comp]
    rintro b ⟨a, rfl⟩
    exact ⟨A.push f a, rfl⟩
  · rw [(h19 X Z (f ≫ g) hfg).1, (h19 Y Z g hg).1]
    exact hcard
  · rw [(h19 Y Z g hg).1]
    exact Nat.card_pos.ne'

/-- Every norm subgroup is already the norm subgroup of its maximal
abelian intermediate cover. The V2 index clause closes this descent step. -/
theorem maximalAbelian_norm_range_eq (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) :
    (A.push f).range = (A.push (maximalAbelianSecondMap G f x)).range := by
  let a := maximalAbelianFirstMap G f hf x
  let b := maximalAbelianSecondMap G f x
  have hab : a ≫ b = f := maximalAbelianIntermediate_factor G f hf x
  have habG : IsGaloisMap G (a ≫ b) := by rw [hab]; exact hf
  have hbG : IsGaloisMap G b := maximalAbelianSecondMap_isGalois G f hf x
  have hcard : Nat.card (Abelianization ↥(deck G f)) =
      Nat.card (Abelianization ↥(deck G b)) :=
    Nat.card_congr (Equiv.ofBijective _
      (maximalAbelianDeckProjection_abelianization_bijective G f hf x))
  have hcard' : Nat.card (Abelianization ↥(deck G (a ≫ b))) =
      Nat.card (Abelianization ↥(deck G b)) := by rw [hab]; exact hcard
  simpa only [hab] using tower_norm_range_eq A h19 a b habG hbG hcard'

/-- At a perfect deck group the V2 index clause forces norm surjectivity. -/
theorem perfectDeck_push_surjective (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    [Group.IsPerfect ↥(deck G f)] : Function.Surjective (A.push f) := by
  have hsub : Subsingleton (Abelianization ↥(deck G f)) := by
    refine ⟨fun a b => ?_⟩
    have hall : ∀ c : Abelianization ↥(deck G f), c = 1 := by
      intro c
      induction c using QuotientGroup.induction_on with
      | _ c =>
        exact (QuotientGroup.eq_one_iff _).mpr Group.IsPerfect.mem_commutator
    exact (hall a).trans (hall b).symm
  have hcard : Nat.card (Abelianization ↥(deck G f)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.index_eq_one.mp
  rw [(h19 X Y f hf).1, hcard]

/-- Under V2, an injective finite reciprocity map is automatically an
isomorphism; surjectivity need not be proved separately. -/
theorem finite_reciprocity_bijective_of_injective (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (r : Abelianization ↥(deck G f) →*
      Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hinj : Function.Injective r) : Function.Bijective r := by
  classical
  letI := normQuotient_finite A h19 f hf
  letI : Fintype (Abelianization ↥(deck G f)) := Fintype.ofFinite _
  letI : Fintype (A.obj Y ⧸ (A.push f).range) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  change Nat.card (Abelianization ↥(deck G f)) =
    Nat.card (A.obj Y ⧸ (A.push f).range)
  rw [← AddSubgroup.index_eq_card, (h19 X Y f hf).1]

/-- V2 closes all nonabelian finite-level obstructions once the canonical
prime-degree maps are isomorphisms. The prime-degree premise is explicit;
it has not been added to the benchmark statement. -/
theorem allFinite_reciprocity_bijective_of_prime
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    (hprime : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f)
      (y : Y.carrier), Nat.Prime (Nat.card {a : X.carrier // f.1 a = y}) →
      Function.Bijective (r X Y f hf))
    (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f) :
    Function.Bijective (r X Y f hf) := by
  apply finite_reciprocity_bijective_of_injective A h19 f hf
  exact reciprocityFamily_injective G d hd hd_cont hd_surj Zmod ιZ hZ A v hv
    h18 (IV_6_ex19.hyp19All_imp_hyp19 A h19) r hr hprime f hf

/-- For a prime-order domain, the sole obstruction to injectivity of a
homomorphism is its being the trivial homomorphism. -/
theorem prime_order_injective_iff_nontrivial
    {D E : Type*} [Group D] [Group E]
    (hp : (Nat.card D).Prime) (r : D →* E) :
    Function.Injective r ↔ ∃ ε : D, r ε ≠ 1 := by
  letI : Fact (Nat.card D).Prime := ⟨hp⟩
  constructor
  · intro hr
    by_contra h
    have hall : ∀ ε : D, r ε = 1 := by simpa using h
    have hsub : Subsingleton D :=
      ⟨fun a b => hr ((hall a).trans (hall b).symm)⟩
    have hcard : Nat.card D = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
    exact hp.ne_one hcard
  · rintro ⟨ε, hε⟩
    rcases r.ker.eq_bot_or_eq_top_of_prime_card with hker | hker
    · exact r.ker_eq_bot_iff.mp hker
    · have hmem : ε ∈ r.ker := hker ▸ Subgroup.mem_top ε
      exact False.elim (hε hmem)

/-- The precise remaining prime-degree obligation can be expressed as one
nonzero canonical norm class, without an assumed isomorphism. -/
theorem prime_reciprocity_bijective_iff_nontrivial (A : GModulation G)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (y : Y.carrier) (hp : (Nat.card {a : X.carrier // f.1 a = y}).Prime)
    (r : Abelianization ↥(deck G f) →*
      Multiplicative (A.obj Y ⧸ (A.push f).range)) :
    Function.Bijective r ↔ ∃ ε : Abelianization ↥(deck G f), r ε ≠ 1 := by
  have hcard : (Nat.card ↥(deck G f)).Prime := by
    rw [IV_6_ex19.deck_card_eq_fiber f hf y]
    exact hp
  letI : Fact (Nat.card ↥(deck G f)).Prime := ⟨hcard⟩
  letI : IsCyclic ↥(deck G f) := isCyclic_of_prime_card rfl
  obtain ⟨σ, hσ⟩ := finiteCyclicDeck_generator G f
  have habcard : (Nat.card (Abelianization ↥(deck G f))).Prime := by
    rw [IV_6_ex19.card_abelianization_deck_eq f σ hσ]
    exact hcard
  constructor
  · intro hr
    exact (prime_order_injective_iff_nontrivial habcard r).mp hr.1
  · intro hn
    exact finite_reciprocity_bijective_of_injective A h19 f hf r
      ((prime_order_injective_iff_nontrivial habcard r).mpr hn)

end NT0319V2



/- Inlined from .workspace/tmp/NT0319R3FiniteReduction.lean; original attribution retained. -/


/-! NT0319 round 3: quotient-level comparison reduction.
All previous partial modules are copied inline with their original attribution.
This is a conditional reduction, not the benchmark statement. -/

/- Inlined from NT0319R3CompactComparison.lean. -/

/-! NT0319 round 3. The completion comparison from compatible, separating
finite quotients of a compact group. This addresses the inverse-limit step
rather than assuming an isomorphism of completions. -/
namespace NT0319R3CompactComparison
open LeanNTBench.LocalField
open LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u w

section QuotientSystem
variable {B I K : Type*} [AddCommGroup B] [Preorder I] [AddCommGroup K]
variable (S : QuotientSystem B I) (q : ∀ i, K →+ S.Level i)
variable (hq : ∀ {i j} (h : i ≤ j) (k : K), S.transition h (q j k) = q i k)

/-- The map from compatible level maps to the compatible-family model. -/
def comparison : K →+ S.Completion where
  toFun k := ⟨fun i => q i k, fun h => hq h k⟩
  map_zero' := by apply Subtype.ext; funext i; exact map_zero (q i)
  map_add' a b := by apply Subtype.ext; funext i; exact map_add (q i) a b

@[simp] theorem comparison_projection (i : I) (k : K) :
    S.projection i (comparison S q hq k) = q i k := rfl

/-- Separation at the quotient levels is exactly injectivity of the
comparison map. -/
theorem comparison_injective
    (hsep : ∀ a b : K, (∀ i, q i a = q i b) → a = b) :
    Function.Injective (comparison S q hq) := by
  intro a b hab
  apply hsep a b
  intro i
  exact congrArg (fun c : S.Completion => c.1 i) hab

variable [TopologicalSpace K] [CompactSpace K] [Nonempty I]
variable [∀ i, TopologicalSpace (S.Level i)] [∀ i, T1Space (S.Level i)]

/-- Compactness upgrades separate level surjectivity to simultaneous
surjectivity, provided the levels admit common refinements. -/
theorem comparison_surjective
    (hdir : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k)
    (hcont : ∀ i, Continuous (q i)) (hsurj : ∀ i, Function.Surjective (q i)) :
    Function.Surjective (comparison S q hq) := by
  intro c
  let F : I → Set K := fun i => {k | q i k = c.1 i}
  have hclosed (i : I) : IsClosed (F i) :=
    isClosed_singleton.preimage (hcont i)
  have hnonempty (i : I) : (F i).Nonempty := hsurj i (c.1 i)
  have hanti {i j : I} (h : i ≤ j) : F j ⊆ F i := by
    intro k hk
    change q i k = c.1 i
    change q j k = c.1 j at hk
    rw [← hq h k, hk]
    exact c.2 h
  have hfd : Directed (· ⊇ ·) F := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, hanti hik, hanti hjk⟩
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hfd hnonempty (fun i => (hclosed i).isCompact) hclosed
  refine ⟨k, ?_⟩
  apply Subtype.ext
  funext i
  exact Set.mem_iInter.mp hk i

/-- A compact group with compatible surjective separating maps to the norm
quotients is their actual compatible-family completion. -/
noncomputable def completionEquiv
    (hdir : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k)
    (hcont : ∀ i, Continuous (q i)) (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a b : K, (∀ i, q i a = q i b) → a = b) :
    K ≃+ S.Completion :=
  AddEquiv.ofBijective (comparison S q hq)
    ⟨comparison_injective S q hq hsep, comparison_surjective S q hq hdir hcont hsurj⟩

@[simp] theorem completionEquiv_projection
    (hdir : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k)
    (hcont : ∀ i, Continuous (q i)) (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a b : K, (∀ i, q i a = q i b) → a = b)
    (i : I) (k : K) :
    S.projection i (completionEquiv S q hq hdir hcont hsurj hsep k) = q i k := rfl

/-- The quotient-level formula pins the inverse comparison uniquely. -/
theorem completionEquiv_symm_projection
    (hdir : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k)
    (hcont : ∀ i, Continuous (q i)) (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a b : K, (∀ i, q i a = q i b) → a = b)
    (i : I) (c : S.Completion) :
    q i ((completionEquiv S q hq hdir hcont hsurj hsep).symm c) = c.1 i := by
  exact congrArg (fun x : S.Completion => x.1 i)
    ((completionEquiv S q hq hdir hcont hsurj hsep).apply_symm_apply c)

end QuotientSystem
end NT0319R3CompactComparison


/- Inlined from NT0319R3NormCoverDirected.lean. -/

/-! NT0319 round 3: the actual norm-cover index admits common refinements. -/
namespace NT0319R3NormCoverDirected
open LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem identity_galois (X : BSet G) (hX : IsConn G X) :
    IsGaloisMap G (𝟙 X) := by
  refine ⟨hX, hX, ?_⟩
  intro a b hab
  change a = b at hab
  subst b
  exact ⟨1, (deck G (𝟙 X)).one_mem, rfl⟩

theorem normCover_nonempty (X : BSet G) (hX : IsConn G X) :
    Nonempty (NormCover G X) :=
  ⟨⟨X, 𝟙 X, identity_galois G X hX⟩⟩

/-- A regular quotient by the common action kernel refines both covers. -/
theorem normCover_directed (X : BSet G) (hX : IsConn G X)
    (c d : NormCover G X) : ∃ e : NormCover G X, c ≤ e ∧ d ≤ e := by
  classical
  let x : X.carrier := Classical.choice hX.1
  let z : c.source.carrier := c.pointAbove G x
  let w : d.source.carrier := d.pointAbove G x
  let N := commonActionKernel G c d.source
  have hOpen : IsOpen (N : Set G) := commonActionKernel_isOpen G c
  have hNc : N ≤ MulAction.stabilizer G z :=
    commonActionKernel_le_stabilizer_right G c z
  have hNd : N ≤ MulAction.stabilizer G w :=
    commonActionKernel_le_stabilizer_left G c w
  have hN : N ≤ MulAction.stabilizer G x := by
    have hz := hNc.trans (stabilizer_le_map G c.map z)
    simpa only [z, NormCover.map_pointAbove] using hz
  let e : NormCover G X :=
    { source := quotObj G N hOpen
      map := quotientPointMor G N hOpen x hN
      galois := quotientPointMor_isGalois G N hOpen hX x hN }
  refine ⟨e, ?_, ?_⟩
  · refine ⟨quotientPointMor G N hOpen z hNc, ?_⟩
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change c.map.1 (g • z) = g • x
      rw [c.map.2]
      exact congrArg (fun y => g • y) (NormCover.map_pointAbove G c x)
  · refine ⟨quotientPointMor G N hOpen w hNd, ?_⟩
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change d.map.1 (g • w) = g • x
      rw [d.map.2]
      exact congrArg (fun y => g • y) (NormCover.map_pointAbove G d x)

end NT0319R3NormCoverDirected

/- Inlined from NT0319R3ConnectedComparison.lean. -/

/-! NT0319, round 3: extending comparisons on connected objects.
The orbit-part induction and elementary Mackey calculations below are
adapted from the standalone NT0310 proof in
solutions/Neukirch_ANT_IV_6_Ex11.lean, retaining this attribution.
Here orbit objects are actual invariant subsets, so no orbit-double-functor
imports or shared proof-support modules are required. -/
namespace NT0319R3ConnectedComparison
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

abbrev OI (X : BSet G) := MulAction.orbitRel.Quotient G X.carrier
noncomputable instance (X : BSet G) : Fintype (OI X) := Fintype.ofFinite _

def orbitCarrier (X : BSet G) (o : OI X) : SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk'' x : OI X) = o}
  smul_mem' g x hx := by
    have h : (Quotient.mk'' (g • x) : OI X) = Quotient.mk'' x :=
      Quotient.sound' ⟨g, rfl⟩
    exact h.trans hx

def orbitObj (X : BSet G) (o : OI X) : BSet G where
  carrier := orbitCarrier X o
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

def orbitInclusion (X : BSet G) (o : OI X) : orbitObj X o ⟶ X :=
  ⟨Subtype.val, fun _ _ => rfl⟩

theorem orbitInclusion_injective (X : BSet G) (o : OI X) :
    Function.Injective (orbitInclusion X o).1 := Subtype.val_injective

theorem orbitInclusion_image (X : BSet G) (o : OI X) (x : X.carrier) :
    (∃ q, (orbitInclusion X o).1 q = x) ↔ (Quotient.mk'' x : OI X) = o := by
  constructor
  · rintro ⟨q, rfl⟩
    exact q.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem orbitObj_connected (X : BSet G) (o : OI X) : IsConn G (orbitObj X o) := by
  refine ⟨⟨⟨o.out, Quotient.out_eq' o⟩⟩, ?_⟩
  intro x y
  have hxy : (Quotient.mk'' x.1 : OI X) = Quotient.mk'' y.1 := x.2.trans y.2.symm
  obtain ⟨g, hg⟩ := Quotient.exact' hxy.symm
  exact ⟨g, Subtype.ext hg⟩

noncomputable def orbitPartCarrier (X : BSet G) (S : Finset (OI X)) :
    SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk'' x : OI X) ∈ S}
  smul_mem' g x hx := by
    have htag : (Quotient.mk'' (g • x) : OI X) = Quotient.mk'' x :=
      Quotient.sound' ⟨g, rfl⟩
    change (Quotient.mk'' (g • x) : OI X) ∈ S
    rw [htag]
    exact hx

noncomputable def orbitPart (X : BSet G) (S : Finset (OI X)) : BSet G where
  carrier := orbitPartCarrier X S
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

def orbitPartInclusion (X : BSet G) (S : Finset (OI X)) :
    orbitPart X S ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

noncomputable def orbitToPart (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∈ S) :
    orbitObj X o ⟶ orbitPart X S :=
  ⟨fun q => ⟨(orbitInclusion X o).1 q, by
      have htag : (Quotient.mk'' ((orbitInclusion X o).1 q) : OI X) = o :=
        (orbitInclusion_image X o _).1 ⟨q, rfl⟩
      change (Quotient.mk'' ((orbitInclusion X o).1 q) : OI X) ∈ S
      rwa [htag]⟩,
    fun s q => Subtype.ext ((orbitInclusion X o).2 s q)⟩

noncomputable def orbitPartInsertLeft (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∉ S) : orbitObj X o ⟶ orbitPart X (Finset.cons o S ho) :=
  by
    classical
    exact orbitToPart X (Finset.cons o S ho) o (Finset.mem_cons_self o S)

def orbitPartInsertRight (X : BSet G) (S : Finset (OI X)) (o : OI X) (ho : o ∉ S) :
    orbitPart X S ⟶ orbitPart X (Finset.cons o S ho) :=
  by
    classical
    exact ⟨fun x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩, fun _ _ => rfl⟩

theorem orbitPartInsert_disjoint (X : BSet G) (S : Finset (OI X))
    (o : OI X) (ho : o ∉ S) :
    IsDisjointUnion G (orbitObj X o) (orbitPart X S)
      (orbitPart X (Finset.cons o S ho)) (orbitPartInsertLeft X S o ho)
      (orbitPartInsertRight X S o ho) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    apply orbitInclusion_injective X o
    exact congrArg (fun z : (orbitPart X (Finset.cons o S ho)).carrier => z.1) h
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun z : (orbitPart X (Finset.cons o S ho)).carrier => z.1) h
  · intro z
    by_cases hz : (Quotient.mk'' z.1 : OI X) = o
    · left
      obtain ⟨q, hq⟩ := (orbitInclusion_image X o z.1).2 hz
      exact ⟨q, Subtype.ext hq⟩
    · right
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      change (Quotient.mk'' z.1 : OI X) ∈ S
      have hm : (Quotient.mk'' z.1 : OI X) ∈ Finset.cons o S ho := z.2
      rw [Finset.mem_cons] at hm
      exact hm.resolve_left hz
  · intro q y h
    have htag : (Quotient.mk'' y.1 : OI X) = o := by
      rw [← orbitInclusion_image X o]
      exact ⟨q, congrArg Subtype.val h⟩
    exact ho (htag ▸ y.2)

theorem orbitPart_empty_subsingleton (B : GModulation G) (X : BSet G) :
    Subsingleton (B.obj (orbitPart X ∅)) := by
  constructor
  intro a b
  let E := orbitPart X ∅
  have hempty (x : E.carrier) : False := by
    have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
    simpa using hx
  have hu : IsDisjointUnion G E E E (𝟙 E) (𝟙 E) := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro z
      exact False.elim (hempty z)
    · intro x
      exact False.elim (hempty x)
  have hs := (B.additive (𝟙 E) (𝟙 E) hu).2 (a, b)
  obtain ⟨c, hc⟩ := hs
  have ha : c = a := by
    have := congrArg Prod.fst hc
    simpa [B.pull_id] using this
  have hb : c = b := by
    have := congrArg Prod.snd hc
    simpa [B.pull_id] using this
  exact ha.symm.trans hb

noncomputable def orbitPartPullTuple (B : GModulation G) (X : BSet G)
    (S : Finset (OI X)) :
    B.obj (orbitPart X S) → (∀ o : {o : OI X // o ∈ S}, B.obj (orbitObj X o.1)) :=
  fun b o => B.pull (orbitToPart X S o.1 o.2) b

theorem orbitPartPullTuple_bijective (B : GModulation G) (X : BSet G)
    (S : Finset (OI X)) : Function.Bijective (orbitPartPullTuple B X S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro a b _
        exact (orbitPart_empty_subsingleton B X).elim a b
      · intro f
        exact ⟨0, by funext o; exact False.elim (Finset.notMem_empty o.1 o.2)⟩
  | @insert o S ho ih =>
      rw [← Finset.cons_eq_insert o S ho]
      let L := orbitPartInsertLeft X S o ho
      let R := orbitPartInsertRight X S o ho
      have hadd := B.additive (orbitPartInsertLeft X S o ho)
        (orbitPartInsertRight X S o ho) (orbitPartInsert_disjoint X S o ho)
      let split : B.obj (orbitPart X (Finset.cons o S ho)) →
          B.obj (orbitObj X o) × B.obj (orbitPart X S) :=
        fun b => (B.pull L b, B.pull R b)
      have hsplit : Function.Bijective split := hadd
      let tail : B.obj (orbitPart X S) →
          (∀ p : {p : OI X // p ∈ S}, B.obj (orbitObj X p.1)) :=
        orbitPartPullTuple B X S
      have htail : Function.Bijective tail := ih
      let pack : B.obj (orbitObj X o) ×
          (∀ p : {p : OI X // p ∈ S}, B.obj (orbitObj X p.1)) →
          (∀ p : {p : OI X // p ∈ Finset.cons o S ho},
            B.obj (orbitObj X p.1)) := fun z p =>
        if hpo : p.1 = o then hpo.symm ▸ z.1
        else z.2 ⟨p.1, (Finset.mem_cons.mp p.2).resolve_left hpo⟩
      have hpack : Function.Bijective pack := by
        constructor
        · intro a b hab
          apply Prod.ext
          · have h := congr_fun hab ⟨o, Finset.mem_cons_self o S⟩
            simpa [pack] using h
          · funext p
            have h := congr_fun hab ⟨p.1, Finset.mem_cons_of_mem p.2⟩
            have hne : p.1 ≠ o := fun hp => ho (hp ▸ p.2)
            simpa only [pack, dif_neg hne] using h
        · intro f
          let z0 := f ⟨o, Finset.mem_cons_self o S⟩
          let zS : ∀ p : {p : OI X // p ∈ S},
              B.obj (orbitObj X p.1) :=
            fun p => f ⟨p.1, Finset.mem_cons_of_mem p.2⟩
          refine ⟨(z0, zS), ?_⟩
          funext p
          simp only [pack]
          split_ifs with hp
          · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
            subst p
            rfl
          · rfl
      have hcomposite : Function.Bijective
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) :=
        hpack.comp ((Function.bijective_id.prodMap htail).comp hsplit)
      rw [show orbitPartPullTuple B X (Finset.cons o S ho) =
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) from ?_]
      · exact hcomposite
      · funext b p
        simp only [orbitPartPullTuple, split, tail, pack]
        split_ifs with hp
        · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
          subst p
          rfl
        · have hpS : p.1 ∈ S := (Finset.mem_cons.mp p.2).resolve_left hp
          change B.pull (orbitToPart X (Finset.cons o S ho) p.1 p.2) b =
            B.pull (orbitToPart X S p.1 hpS) (B.pull R b)
          have hc : orbitToPart X S p.1 hpS ≫ R =
              orbitToPart X (Finset.cons o S ho) p.1 p.2 := by
            apply Subtype.ext
            rfl
          have hcomp := DFunLike.congr_fun (B.pull_comp (orbitToPart X S p.1 hpS) R) b
          rw [hc] at hcomp
          exact hcomp

def orbitPartEmptyTo (X Y : BSet G) : orbitPart X ∅ ⟶ Y :=
  ⟨fun x => False.elim (by
      have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
      simpa using hx),
    fun _ x => False.elim (by
      have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
      simpa using hx)⟩

theorem self_cartesian_of_injective {X Z : BSet G} (i : X ⟶ Z)
    (hi : Function.Injective i.1) :
    IsCartesianSq G X Z X X (𝟙 X) (𝟙 X) i i := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a b hab
  refine ⟨a, ⟨rfl, hi hab⟩, ?_⟩
  intro w hw
  exact hw.1

theorem disjoint_cartesian_empty (X : BSet G) {L R Z : BSet G}
    (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) :
    IsCartesianSq G R Z (orbitPart X ∅) L
      (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i := by
  refine ⟨fun x => False.elim (by
    have hx : (Quotient.mk'' x.1 : OI X) ∈ (∅ : Finset (OI X)) := x.2
    simpa using hx), ?_⟩
  intro a b hab
  exact False.elim (h b a hab.symm)

theorem pull_push_self_of_injective (B : GModulation G) {X Z : BSet G}
    (i : X ⟶ Z) (hi : Function.Injective i.1) :
    (B.pull i).comp (B.push i) = AddMonoidHom.id _ := by
  have hm := B.mackey (𝟙 X) (𝟙 X) i i (self_cartesian_of_injective i hi)
  symm
  simpa only [B.pull_id, B.push_id, AddMonoidHom.comp_id,
    AddMonoidHom.id_comp] using hm

theorem pull_push_disjoint_eq_zero (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) (a : B.obj R) :
    B.pull i (B.push j a) = 0 := by
  have hm := DFunLike.congr_fun
    (B.mackey (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i
      (disjoint_cartesian_empty X i j h)) a
  change B.push (orbitPartEmptyTo X L) (B.pull (orbitPartEmptyTo X R) a) =
    B.pull i (B.push j a) at hm
  have hz : B.pull (orbitPartEmptyTo X R) a = 0 :=
    (orbitPart_empty_subsingleton B X).elim _ 0
  rw [hz, map_zero] at hm
  simpa using hm.symm

theorem disjointPush_bijective (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : IsDisjointUnion G L R Z i j) :
    Function.Bijective (fun z : B.obj L × B.obj R => B.push i z.1 + B.push j z.2) := by
  let split : B.obj Z → B.obj L × B.obj R := fun c => (B.pull i c, B.pull j c)
  let join : B.obj L × B.obj R → B.obj Z :=
    fun z => B.push i z.1 + B.push j z.2
  have hs : Function.Bijective split := B.additive i j h
  have hsj : Function.LeftInverse split join := by
    intro z
    apply Prod.ext
    · change B.pull i (B.push i z.1 + B.push j z.2) = z.1
      rw [map_add, show B.pull i (B.push i z.1) = z.1 from
          DFunLike.congr_fun (pull_push_self_of_injective B i h.1) z.1,
        pull_push_disjoint_eq_zero B X i j h.2.2.2 z.2, add_zero]
    · change B.pull j (B.push i z.1 + B.push j z.2) = z.2
      rw [map_add, pull_push_disjoint_eq_zero B X j i
        (fun r l => (h.2.2.2 l r).symm) z.1,
        show B.pull j (B.push j z.2) = z.2 from
          DFunLike.congr_fun (pull_push_self_of_injective B j h.2.1) z.2,
        zero_add]
  exact ⟨hsj.injective, fun c => ⟨split c, hs.1 (hsj (split c))⟩⟩

noncomputable def orbitPartFullTo (X : BSet G) : orbitPart X Finset.univ ⟶ X :=
  orbitPartInclusion X Finset.univ

noncomputable def orbitPartFullFrom (X : BSet G) : X ⟶ orbitPart X Finset.univ :=
  ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ => rfl⟩

theorem orbitPartFull_left (X : BSet G) :
    orbitPartFullFrom X ≫ orbitPartFullTo X = 𝟙 X := by
  apply Subtype.ext
  rfl

theorem orbitPartFull_right (X : BSet G) :
    orbitPartFullTo X ≫ orbitPartFullFrom X = 𝟙 (orbitPart X Finset.univ) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  apply Subtype.ext
  rfl

theorem orbitPartFull_pull_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (B.pull (orbitPartFullTo X)) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  let f := B.pull (orbitPartFullTo X)
  let g := B.pull (orbitPartFullFrom X)
  have hfg : f.comp g = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullTo X)).comp (B.pull (orbitPartFullFrom X)) = _
    rw [← B.pull_comp, orbitPartFull_right, B.pull_id]
  have hgf : g.comp f = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullFrom X)).comp (B.pull (orbitPartFullTo X)) = _
    rw [← B.pull_comp, orbitPartFull_left, B.pull_id]
  exact ⟨fun a b h => by
      have := congrArg g h
      have ha := DFunLike.congr_fun hgf a
      have hb := DFunLike.congr_fun hgf b
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        ha.symm.trans (this.trans hb),
    fun b => ⟨g b, by
      exact DFunLike.congr_fun hfg b⟩⟩

noncomputable def allOrbitPullTuple (B : GModulation G) (X : BSet G) :
    B.obj X → (∀ o : OI X, B.obj (orbitObj X o)) :=
  fun b o => B.pull (orbitInclusion X o) b

theorem allOrbitPullTuple_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (allOrbitPullTuple B X) := by
  classical
  letI : Fintype (OI X) := Fintype.ofFinite _
  let p := B.pull (orbitPartFullTo X)
  let t := orbitPartPullTuple B X Finset.univ
  let drop : (∀ o : {o : OI X // o ∈ (Finset.univ : Finset (OI X))},
      B.obj (orbitObj X o.1)) →
      (∀ o : OI X, B.obj (orbitObj X o)) :=
    fun a o => a ⟨o, Finset.mem_univ o⟩
  have hdrop : Function.Bijective drop := by
    constructor
    · intro a b h
      funext o
      have := congr_fun h o.1
      simpa only [drop] using this
    · intro a
      exact ⟨fun o => a o.1, by funext o; rfl⟩
  have hc : allOrbitPullTuple B X = fun b => drop (t (p b)) := by
    funext b o
    change B.pull (orbitInclusion X o) b =
      B.pull (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (B.pull (orbitPartFullTo X) b)
    have hp := DFunLike.congr_fun
      (B.pull_comp (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (orbitPartFullTo X)) b
    have hm : orbitToPart X Finset.univ o (Finset.mem_univ o) ≫
        orbitPartFullTo X = orbitInclusion X o := by
      apply Subtype.ext
      rfl
    rw [hm] at hp
    exact hp
  rw [hc]
  exact hdrop.comp ((orbitPartPullTuple_bijective B X Finset.univ).comp
    (orbitPartFull_pull_bijective B X))


/-- The connected pieces of an equivariant map. -/
noncomputable def orbitMap {X Y : BSet G} (f : X ⟶ Y) (o : OI X) : OI Y :=
  Quotient.mk'' (f.1 o.out)

theorem orbitMap_eq {X Y : BSet G} (f : X ⟶ Y) (o : OI X)
    (x : (orbitObj X o).carrier) :
    (Quotient.mk'' (f.1 x.1) : OI Y) = orbitMap f o := by
  have hx : (Quotient.mk'' x.1 : OI X) = Quotient.mk'' o.out :=
    x.2.trans (Quotient.out_eq' o).symm
  obtain ⟨g, hg⟩ := Quotient.exact' hx
  apply Quotient.sound'
  refine ⟨g, ?_⟩
  change g • o.out = x.1 at hg
  change g • f.1 o.out = f.1 x.1
  rw [← f.2, hg]

noncomputable def orbitMor {X Y : BSet G} (f : X ⟶ Y) (o : OI X) :
    orbitObj X o ⟶ orbitObj Y (orbitMap f o) :=
  ⟨fun x => ⟨f.1 x.1, orbitMap_eq f o x⟩, fun g x => Subtype.ext (f.2 g x.1)⟩

theorem orbitMor_inclusion {X Y : BSet G} (f : X ⟶ Y) (o : OI X) :
    orbitMor f o ≫ orbitInclusion Y (orbitMap f o) = orbitInclusion X o ≫ f := by
  apply Subtype.ext
  rfl

noncomputable def orbitTupleEquiv (M : GModulation G) (X : BSet G) :
    M.obj X ≃+ (∀ o : OI X, M.obj (orbitObj X o)) :=
  AddEquiv.ofBijective
    ({ toFun := allOrbitPullTuple M X
       map_zero' := by funext o; exact map_zero _
       map_add' := by intro a b; funext o; exact map_add _ _ _ } :
      M.obj X →+ (∀ o : OI X, M.obj (orbitObj X o)))
    (allOrbitPullTuple_bijective M X)

@[simp] theorem orbitTupleEquiv_apply (M : GModulation G) (X : BSet G)
    (a : M.obj X) (o : OI X) :
    orbitTupleEquiv M X a o = M.pull (orbitInclusion X o) a := rfl

theorem orbitInclusion_disjoint (X : BSet G) {o p : OI X} (h : o ≠ p)
    (x : (orbitObj X o).carrier) (y : (orbitObj X p).carrier) :
    (orbitInclusion X o).1 x ≠ (orbitInclusion X p).1 y := by
  intro hxy
  apply h
  exact x.2.symm.trans ((congrArg (fun z : X.carrier =>
    (Quotient.mk'' z : OI X)) hxy).trans y.2)

theorem orbit_decomposition (M : GModulation G) (X : BSet G) (a : M.obj X) :
    (∑ o : OI X, M.push (orbitInclusion X o) (M.pull (orbitInclusion X o) a)) = a := by
  classical
  apply (allOrbitPullTuple_bijective M X).1
  funext o
  change M.pull (orbitInclusion X o) (∑ p : OI X, _) = _
  rw [map_sum, Finset.sum_eq_single o]
  · exact DFunLike.congr_fun
      (pull_push_self_of_injective M (orbitInclusion X o)
        (orbitInclusion_injective X o)) _
  · intro p _ hp
    exact pull_push_disjoint_eq_zero M X _ _ (orbitInclusion_disjoint X hp.symm) _
  · simp

/-- A natural comparison supplied only on connected objects. -/
structure ConnectedHomData (M N : GModulation G) where
  app : ∀ X : BSet G, IsConn G X → M.obj X →+ N.obj X
  pull : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y),
    (app X hX).comp (M.pull f) = (N.pull f).comp (app Y hY)
  push : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y),
    (app Y hY).comp (M.push f) = (N.push f).comp (app X hX)

variable {M N : GModulation G}

noncomputable def ConnectedHomData.extensionApp (e : ConnectedHomData M N) (X : BSet G) :
    M.obj X →+ N.obj X :=
  (orbitTupleEquiv N X).symm.toAddMonoidHom.comp
    ({ toFun := fun a o => e.app (orbitObj X o) (orbitObj_connected X o)
          (M.pull (orbitInclusion X o) a)
       map_zero' := by funext o; rw [map_zero, map_zero]; rfl
       map_add' := by intro a b; funext o; rw [map_add, map_add]; rfl } :
       M.obj X →+ (∀ o : OI X, N.obj (orbitObj X o)))

@[simp] theorem ConnectedHomData.extensionApp_pull (e : ConnectedHomData M N)
    (X : BSet G) (a : M.obj X) (o : OI X) :
    N.pull (orbitInclusion X o) (e.extensionApp X a) =
      e.app (orbitObj X o) (orbitObj_connected X o) (M.pull (orbitInclusion X o) a) := by
  exact congrFun ((orbitTupleEquiv N X).apply_symm_apply _) o

theorem ConnectedHomData.extensionApp_push_inclusion (e : ConnectedHomData M N)
    (X : BSet G) (o : OI X) (a : M.obj (orbitObj X o)) :
    e.extensionApp X (M.push (orbitInclusion X o) a) =
      N.push (orbitInclusion X o) (e.app (orbitObj X o) (orbitObj_connected X o) a) := by
  classical
  apply (allOrbitPullTuple_bijective N X).1
  funext p
  change N.pull (orbitInclusion X p) _ = N.pull (orbitInclusion X p) _
  rw [e.extensionApp_pull]
  by_cases hp : p = o
  · subst p
    rw [show M.pull (orbitInclusion X o) (M.push (orbitInclusion X o) a) = a from
      DFunLike.congr_fun (pull_push_self_of_injective M _ (orbitInclusion_injective X o)) a]
    exact (DFunLike.congr_fun
      (pull_push_self_of_injective N _ (orbitInclusion_injective X o)) _).symm
  · rw [pull_push_disjoint_eq_zero M X _ _ (orbitInclusion_disjoint X hp) a,
      map_zero, pull_push_disjoint_eq_zero N X _ _ (orbitInclusion_disjoint X hp)]

theorem ConnectedHomData.extensionApp_natural_pull (e : ConnectedHomData M N)
    {X Y : BSet G} (f : X ⟶ Y) :
    (e.extensionApp X).comp (M.pull f) = (N.pull f).comp (e.extensionApp Y) := by
  apply AddMonoidHom.ext
  intro a
  apply (allOrbitPullTuple_bijective N X).1
  funext o
  change N.pull (orbitInclusion X o) (e.extensionApp X (M.pull f a)) =
    N.pull (orbitInclusion X o) (N.pull f (e.extensionApp Y a))
  rw [e.extensionApp_pull]
  have hM := M.pull_comp (orbitMor f o) (orbitInclusion Y (orbitMap f o))
  rw [orbitMor_inclusion, M.pull_comp] at hM
  have hN := N.pull_comp (orbitMor f o) (orbitInclusion Y (orbitMap f o))
  rw [orbitMor_inclusion, N.pull_comp] at hN
  rw [← show M.pull (orbitMor f o) (M.pull (orbitInclusion Y (orbitMap f o)) a) =
      M.pull (orbitInclusion X o) (M.pull f a) from (DFunLike.congr_fun hM a).symm]
  rw [show e.app (orbitObj X o) (orbitObj_connected X o)
      (M.pull (orbitMor f o) (M.pull (orbitInclusion Y (orbitMap f o)) a)) =
      N.pull (orbitMor f o)
        (e.app (orbitObj Y (orbitMap f o)) (orbitObj_connected Y (orbitMap f o))
          (M.pull (orbitInclusion Y (orbitMap f o)) a)) from
    DFunLike.congr_fun (e.pull (orbitObj_connected X o)
      (orbitObj_connected Y (orbitMap f o)) (orbitMor f o)) _]
  rw [← e.extensionApp_pull]
  exact (DFunLike.congr_fun hN _).symm

theorem ConnectedHomData.extensionApp_natural_push (e : ConnectedHomData M N)
    {X Y : BSet G} (f : X ⟶ Y) :
    (e.extensionApp Y).comp (M.push f) = (N.push f).comp (e.extensionApp X) := by
  classical
  apply AddMonoidHom.ext
  intro a
  change e.extensionApp Y (M.push f a) = N.push f (e.extensionApp X a)
  conv_lhs => rw [← orbit_decomposition M X a]
  rw [map_sum, map_sum]
  conv_rhs => rw [← orbit_decomposition M X a]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro o _
  let b := M.pull (orbitInclusion X o) a
  change e.extensionApp Y (M.push f (M.push (orbitInclusion X o) b)) =
    N.push f (e.extensionApp X (M.push (orbitInclusion X o) b))
  have hM := M.push_comp (orbitMor f o) (orbitInclusion Y (orbitMap f o))
  rw [orbitMor_inclusion, M.push_comp] at hM
  rw [← show M.push (orbitInclusion Y (orbitMap f o)) (M.push (orbitMor f o) b) =
      M.push f (M.push (orbitInclusion X o) b) from (DFunLike.congr_fun hM b).symm]
  rw [e.extensionApp_push_inclusion, e.extensionApp_push_inclusion]
  rw [show e.app (orbitObj Y (orbitMap f o)) (orbitObj_connected Y (orbitMap f o))
      (M.push (orbitMor f o) b) =
      N.push (orbitMor f o) (e.app (orbitObj X o) (orbitObj_connected X o) b) from
    DFunLike.congr_fun (e.push (orbitObj_connected X o)
      (orbitObj_connected Y (orbitMap f o)) (orbitMor f o)) b]
  have hN := N.push_comp (orbitMor f o) (orbitInclusion Y (orbitMap f o))
  rw [orbitMor_inclusion, N.push_comp] at hN
  exact (DFunLike.congr_fun hN _).symm

noncomputable def ConnectedHomData.extension (e : ConnectedHomData M N) : GModulationHom G M N where
  app := e.extensionApp
  natural_pull := e.extensionApp_natural_pull
  natural_push := e.extensionApp_natural_push

theorem ConnectedHomData.extension_on_connected (e : ConnectedHomData M N)
    (X : BSet G) (hX : IsConn G X) : e.extension.app X = e.app X hX := by
  apply AddMonoidHom.ext
  intro a
  apply (allOrbitPullTuple_bijective N X).1
  funext o
  change N.pull (orbitInclusion X o) (e.extensionApp X a) =
    N.pull (orbitInclusion X o) (e.app X hX a)
  rw [e.extensionApp_pull]
  exact DFunLike.congr_fun (e.pull (orbitObj_connected X o) hX (orbitInclusion X o)) a

theorem ConnectedHomData.extension_bijective (e : ConnectedHomData M N)
    (he : ∀ X hX, Function.Bijective (e.app X hX)) (X : BSet G) :
    Function.Bijective (e.extension.app X) := by
  let E : (∀ o : OI X, M.obj (orbitObj X o)) ≃+ (∀ o : OI X, N.obj (orbitObj X o)) :=
    AddEquiv.piCongrRight (fun o => AddEquiv.ofBijective
      (e.app (orbitObj X o) (orbitObj_connected X o))
      (he (orbitObj X o) (orbitObj_connected X o)))
  have happ : e.extension.app X =
      ((orbitTupleEquiv M X).trans E |>.trans (orbitTupleEquiv N X).symm).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro a
    rfl
  rw [happ]
  exact ((orbitTupleEquiv M X).trans E |>.trans (orbitTupleEquiv N X).symm).bijective

theorem ConnectedHomData.extension_unique (e : ConnectedHomData M N)
    (η : GModulationHom G M N) (hη : ∀ X hX, η.app X = e.app X hX) :
    η = e.extension := by
  apply GModulationHom.ext
  funext X
  apply AddMonoidHom.ext
  intro a
  apply (allOrbitPullTuple_bijective N X).1
  funext o
  change N.pull (orbitInclusion X o) (η.app X a) =
    N.pull (orbitInclusion X o) (e.extensionApp X a)
  rw [e.extensionApp_pull]
  have h := DFunLike.congr_fun (η.natural_pull (orbitInclusion X o)) a
  rw [hη (orbitObj X o) (orbitObj_connected X o)] at h
  exact h.symm

end NT0319R3ConnectedComparison

/- Inlined from NT0319R2Completion.lean. -/

/-! Proof worker NT0319 round 2.  Completion-side reductions for Exercise 20.
This file proves no benchmark target and makes all extra comparison data explicit. -/

namespace NT0319R2Completion
open LeanNTBench.LocalField
open LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u

section QuotientSystem
variable {B I : Type*} [AddCommGroup B] [Preorder I]

/-- The compatible-family completion has precisely the expected kernel. -/
theorem toCompletion_ker (S : QuotientSystem B I) :
    S.toCompletion.ker = ⨅ i, S.subgroup i := by
  ext b
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf]
  constructor
  · intro hb i
    have he := congrArg (fun x : S.Completion => x.1 i) hb
    exact (QuotientAddGroup.eq_zero_iff b).mp he
  · intro hb
    apply Subtype.ext
    funext i
    exact (QuotientAddGroup.eq_zero_iff b).mpr (hb i)

/-- Each quotient projection of a compatible-family completion is onto:
quotient representatives give a single compatible family at all levels. -/
theorem projection_surjective (S : QuotientSystem B I) (i : I) :
    Function.Surjective (S.projection i) := by
  intro q
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (S.subgroup i) q
  exact ⟨S.toCompletion b, rfl⟩

/-- An additive map injective after completion kills exactly universal norms. -/
theorem ker_comp_toCompletion {C : Type*} [AddCommGroup C]
    (S : QuotientSystem B I) (F : S.Completion →+ C)
    (hF : Function.Injective F) :
    (F.comp S.toCompletion).ker = ⨅ i, S.subgroup i := by
  rw [← toCompletion_ker S]
  ext b
  change F (S.toCompletion b) = 0 ↔ S.toCompletion b = 0
  constructor
  · intro hb
    apply hF
    simpa using hb
  · intro hb
    rw [hb, map_zero]

end QuotientSystem

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Translate the cover-indexed kernel into precisely the benchmark's
three nested infima. -/
theorem normCompletionMap_ker (A : GModulation G) (X : BSet G) :
    (normCompletionMap G A X).ker =
      ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range := by
  rw [show (normCompletionMap G A X).ker =
    ⨅ c : NormCover G X, normSubgroup G A c from
      toCompletion_ker (normQuotientSystem G A X)]
  ext a
  simp only [AddSubgroup.mem_iInf]
  constructor
  · intro h Y f hf
    exact h ⟨Y, f, hf⟩
  · intro h c
    exact h c.source c.map c.galois

/-- Identification with the actual compatible-family model transfers its
kernel to any proposed completion modulation. -/
theorem completionHom_ker (A Ahat : GModulation G)
    (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl)
    (X : BSet G) (hX : IsConn G X) :
    (cmpl.app X).ker =
      ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range := by
  obtain ⟨e, he, _, _⟩ := hc
  rw [← normCompletionMap_ker G A X]
  ext a
  change cmpl.app X a = 0 ↔ normCompletionMap G A X a = 0
  rw [← he X hX a, ← (e X hX).map_zero]
  exact (e X hX).injective.eq_iff.symm

/-- Composition of homomorphisms of modulations. -/
def comp {A B C : GModulation G} (F : GModulationHom G A B)
    (H : GModulationHom G B C) : GModulationHom G A C where
  app X := (H.app X).comp (F.app X)
  natural_pull f := by
    ext a
    have hF := DFunLike.congr_fun (F.natural_pull f) a
    have hH := DFunLike.congr_fun (H.natural_pull f) (F.app _ a)
    exact (congrArg (H.app _) hF).trans hH
  natural_push f := by
    ext a
    have hF := DFunLike.congr_fun (F.natural_push f) a
    have hH := DFunLike.congr_fun (H.natural_push f) (F.app _ a)
    exact (congrArg (H.app _) hF).trans hH

/-- Once the completion comparison is constructed, the entire rest of the
Exercise 20 conclusion follows formally, including its exact kernel formula. -/
theorem conclusion_of_completionComparison
    (A P Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl)
    (Psi : GModulationHom G Ahat P)
    (hPsi : ∀ X : BSet G, Function.Bijective (Psi.app X)) :
    ∃ (Theta : GModulationHom G A P) (Psi' : GModulationHom G Ahat P),
      (∀ X : BSet G, IsConn G X →
        (Theta.app X).ker =
          ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range) ∧
      (∀ X : BSet G, Function.Bijective (Psi'.app X)) ∧
      (∀ X : BSet G, (Psi'.app X).comp (cmpl.app X) = Theta.app X) := by
  refine ⟨comp G cmpl Psi, Psi, ?_, hPsi, fun _ => rfl⟩
  intro X hX
  rw [← completionHom_ker G A Ahat cmpl hc X hX]
  ext a
  change Psi.app X (cmpl.app X a) = 0 ↔ cmpl.app X a = 0
  rw [← (Psi.app X).map_zero]
  exact (hPsi X).1.eq_iff

/-- The Ex20 conclusion is equivalent to its sole remaining comparison
isomorphism assertion; the kernel condition is forced by hcompletion. -/
theorem conclusion_iff_completionComparison
    (A P Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl) :
    (∃ (Theta : GModulationHom G A P) (Psi : GModulationHom G Ahat P),
      (∀ X : BSet G, IsConn G X →
        (Theta.app X).ker =
          ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range) ∧
      (∀ X : BSet G, Function.Bijective (Psi.app X)) ∧
      (∀ X : BSet G, (Psi.app X).comp (cmpl.app X) = Theta.app X)) ↔
    ∃ Psi : GModulationHom G Ahat P,
      ∀ X : BSet G, Function.Bijective (Psi.app X) := by
  constructor
  · rintro ⟨Theta, Psi, _, hPsi, _⟩
    exact ⟨Psi, hPsi⟩
  · rintro ⟨Psi, hPsi⟩
    exact conclusion_of_completionComparison G A P Ahat cmpl hc Psi hPsi

end NT0319R2Completion


namespace Neukirch_ANT_IV_6_Ex20
namespace Sec6B.IV_6_ex20
open LeanNTBench.ClassField.Sec6B
open IV_6_common LeanNTBench.ClassField.Sec6B.IV_6_ex20 CategoryTheory
open LeanNTBench.LocalField

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Exact-target reduction: after a componentwise bijective comparison from
`Ahat` to `Pmod` is supplied, all remaining Ex20 clauses are formal. -/
theorem exactTarget_of_comparison
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    (Pmod : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (hP : IsPiAbModulation G Pmod ιP)
    (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hcompletion : IsUniversalNormCompletion G A Ahat cmpl)
    (Psi : GModulationHom G Ahat Pmod)
    (hPsi : ∀ X : BSet G, Function.Bijective (Psi.app X)) :
    ∃ (Theta : GModulationHom G A Pmod) (Psi' : GModulationHom G Ahat Pmod),
      (∀ X : BSet G, IsConn G X →
        (Theta.app X).ker =
          ⨅ (Y : BSet G) (g : Y ⟶ X) (_ : IsGaloisMap G g), (A.push g).range) ∧
      (∀ X : BSet G, Function.Bijective (Psi'.app X)) ∧
      (∀ X : BSet G, (Psi'.app X).comp (cmpl.app X) = Theta.app X) := by
  clear d hd hd_cont hd_surj Zmod ιZ hZ v hv h18 h19 ιP hP
  exact NT0319R2Completion.conclusion_of_completionComparison G A Pmod Ahat cmpl hcompletion Psi hPsi

end IV_6_ex20
end Sec6B
end Neukirch_ANT_IV_6_Ex20


namespace NT0319R3FiniteReduction
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open LeanNTBench.LocalField
open NT0319R3CompactComparison NT0319R3ConnectedComparison
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The compact topology on a connected component of the supplied pi-ab
modulation, transported along its pointed stabilizer identification. -/
@[reducible] noncomputable def pointedTopology (P : GModulation G)
    (ιP : ∀ X : BSet G, IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (X : BSet G) (hX : IsConn G X) : TopologicalSpace (P.obj X) :=
  (ιP X hX (Classical.choice hX.1)).toEquiv.topologicalSpace

theorem pointedTopology_compact (P : GModulation G)
    (ιP : ∀ X : BSet G, IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (X : BSet G) (hX : IsConn G X) :
    @CompactSpace (P.obj X) (pointedTopology G P ιP X hX) := by
  let x := Classical.choice hX.1
  have hclosed : IsClosed (MulAction.stabilizer G x : Set G) :=
    Subgroup.isClosed_of_isOpen _ (X.cont x)
  letI : CompactSpace ↥(MulAction.stabilizer G x) :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : TopologicalSpace (P.obj X) := pointedTopology G P ιP X hX
  exact (ιP X hX x).toEquiv.homeomorph.symm.compactSpace

/-- The precise quotient-level data still needed for Ex20. Each level is an
ACTUAL norm quotient from the authority, with its discrete topology. The
compatibility and naturality equations use the authority's actual refinement
and base-change maps. No perfect-cover descent is hidden as an instance. -/
structure NormQuotientComparisonData (A P : GModulation G)
    (ιP : ∀ X : BSet G, IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) where
  level : ∀ (X : BSet G), IsConn G X → ∀ c : NormCover G X,
    P.obj X →+ (normQuotientSystem G A X).Level c
  compatible : ∀ X hX {c d : NormCover G X} (h : c ≤ d) (a : P.obj X),
    (normQuotientSystem G A X).transition h (level X hX d a) = level X hX c a
  continuous_level : ∀ X hX c,
    @Continuous _ _ (pointedTopology G P ιP X hX) ⊥ (level X hX c)
  surjective_level : ∀ X hX c, Function.Surjective (level X hX c)
  separates : ∀ X hX (a b : P.obj X), (∀ c, level X hX c a = level X hX c b) → a = b
  pull : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (c : NormCover G X) (a : P.obj Y),
    level X hX c (P.pull f a) =
      (normPullSystemHom G A f hX hY).level c
        (level Y hY ((normPullSystemHom G A f hX hY).index c) a)
  push : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (c : NormCover G Y) (a : P.obj X),
    level Y hY c (P.push f a) =
      (normPushSystemHom G A f (canonicalPushRefinement G f hX)).level c
        (level X hX
          ((normPushSystemHom G A f (canonicalPushRefinement G f hX)).index c) a)

variable {G}
variable {A P : GModulation G}
variable {ιP : ∀ X : BSet G, IsConn G X → ∀ x : X.carrier,
  P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))}

noncomputable def NormQuotientComparisonData.comparison
    (q : NormQuotientComparisonData G A P ιP) (X : BSet G) (hX : IsConn G X) :
    P.obj X →+ normCompletion G A X :=
  NT0319R3CompactComparison.comparison (normQuotientSystem G A X)
    (q.level X hX) (q.compatible X hX)

theorem NormQuotientComparisonData.comparison_bijective
    (q : NormQuotientComparisonData G A P ιP) (X : BSet G) (hX : IsConn G X) :
    Function.Bijective (q.comparison X hX) := by
  letI : Nonempty (NormCover G X) := NT0319R3NormCoverDirected.normCover_nonempty G X hX
  letI : TopologicalSpace (P.obj X) := pointedTopology G P ιP X hX
  letI : CompactSpace (P.obj X) := pointedTopology_compact G P ιP X hX
  letI (c : NormCover G X) : TopologicalSpace ((normQuotientSystem G A X).Level c) := ⊥
  letI (c : NormCover G X) : DiscreteTopology ((normQuotientSystem G A X).Level c) :=
    discreteTopology_bot _
  exact ⟨comparison_injective _ _ _ (q.separates X hX),
    comparison_surjective _ _ _ (NT0319R3NormCoverDirected.normCover_directed G X hX)
      (q.continuous_level X hX) (q.surjective_level X hX)⟩

theorem NormQuotientComparisonData.comparison_natural_pull
    (q : NormQuotientComparisonData G A P ιP) {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (a : P.obj Y) :
    q.comparison X hX (P.pull f a) =
      canonicalNormCompletionPull G A f hX hY (q.comparison Y hY a) := by
  apply Subtype.ext
  funext c
  exact q.pull hX hY f c a

theorem NormQuotientComparisonData.comparison_natural_push
    (q : NormQuotientComparisonData G A P ιP) {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (a : P.obj X) :
    q.comparison Y hY (P.push f a) =
      canonicalNormCompletionPush G A f hX (q.comparison X hX a) := by
  apply Subtype.ext
  funext c
  exact q.push hX hY f c a

/-- Inversion of a componentwise bijective hom of modulations. -/
noncomputable def inverseHom {M N : GModulation G} (F : GModulationHom G M N)
    (hF : ∀ X, Function.Bijective (F.app X)) : GModulationHom G N M where
  app X := (AddEquiv.ofBijective (F.app X) (hF X)).symm.toAddMonoidHom
  natural_pull := by
    intro X Y f
    ext a
    apply (hF X).1
    have hnat := DFunLike.congr_fun (F.natural_pull f)
      ((AddEquiv.ofBijective (F.app Y) (hF Y)).symm a)
    simpa using hnat.symm
  natural_push := by
    intro X Y f
    ext a
    apply (hF Y).1
    have hnat := DFunLike.congr_fun (F.natural_push f)
      ((AddEquiv.ofBijective (F.app X) (hF X)).symm a)
    simpa using hnat.symm

theorem inverseHom_bijective {M N : GModulation G} (F : GModulationHom G M N)
    (hF : ∀ X, Function.Bijective (F.app X)) (X : BSet G) :
    Function.Bijective ((inverseHom F hF).app X) :=
  (AddEquiv.ofBijective (F.app X) (hF X)).symm.bijective

/-- Quotient-level data construct the required global comparison, including
all disconnected objects, using only hcompletion on connected objects. -/
theorem NormQuotientComparisonData.exists_completionComparison
    (q : NormQuotientComparisonData G A P ιP)
    (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl) :
    ∃ Ψ : GModulationHom G Ahat P, ∀ X, Function.Bijective (Ψ.app X) := by
  obtain ⟨e, _, hpull, hpush⟩ := hc
  let D : ConnectedHomData P Ahat :=
    { app := fun X hX => (e X hX).symm.toAddMonoidHom.comp (q.comparison X hX)
      pull := by
        intro X Y hX hY f
        ext a
        apply (e X hX).injective
        change e X hX ((e X hX).symm (q.comparison X hX (P.pull f a))) =
          e X hX (Ahat.pull f ((e Y hY).symm (q.comparison Y hY a)))
        rw [AddEquiv.apply_symm_apply, hpull, AddEquiv.apply_symm_apply]
        exact q.comparison_natural_pull hX hY f a
      push := by
        intro X Y hX hY f
        ext a
        apply (e Y hY).injective
        change e Y hY ((e Y hY).symm (q.comparison Y hY (P.push f a))) =
          e Y hY (Ahat.push f ((e X hX).symm (q.comparison X hX a)))
        rw [AddEquiv.apply_symm_apply, hpush, AddEquiv.apply_symm_apply]
        exact q.comparison_natural_push hX hY f a }
  have hD (X : BSet G) (hX : IsConn G X) : Function.Bijective (D.app X hX) :=
    (e X hX).symm.bijective.comp (q.comparison_bijective X hX)
  exact ⟨inverseHom D.extension (D.extension_bijective hD),
    inverseHom_bijective D.extension (D.extension_bijective hD)⟩

/-- The full Ex20 conclusion follows from the displayed quotient-level
obligations. Those obligations have NOT been derived from Hyp18 and Hyp19. -/
theorem conclusion_of_normQuotientComparison
    (q : NormQuotientComparisonData G A P ιP)
    (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl) :
    ∃ (Θ : GModulationHom G A P) (Ψ : GModulationHom G Ahat P),
      (∀ X : BSet G, IsConn G X →
        (Θ.app X).ker =
          ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range) ∧
      (∀ X : BSet G, Function.Bijective (Ψ.app X)) ∧
      (∀ X : BSet G, (Ψ.app X).comp (cmpl.app X) = Θ.app X) := by
  obtain ⟨Ψ, hΨ⟩ := q.exists_completionComparison Ahat cmpl hc
  exact NT0319R2Completion.conclusion_of_completionComparison G A P Ahat cmpl hc Ψ hΨ

end NT0319R3FiniteReduction


/- Inlined from .workspace/tmp/NT0319V2Valuation.lean; original attribution retained. -/


namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- An integer valuation which is not divisible by the inertia degree
certifies a nonzero norm class. The divisibility step uses the henselian
image condition, not an assumed integer-valued valuation. -/
theorem not_norm_of_integer_valuation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y)
    (x : X.carrier) (b : A.obj Y) (m : ℤ)
    (hb : ιZ Y hY (v.app Y b) = (m : ZHatModel))
    (hn : 0 < inertiaDeg G d f x)
    (hm : ¬ (inertiaDeg G d f x : ℤ) ∣ m) :
    b ∉ (A.push f).range := by
  rintro ⟨a, ha⟩
  obtain ⟨V, _, _, hdiv, hV⟩ := hv
  have hva : ιZ X hX (v.app X a) ∈ V := by
    rw [← hV X hX]
    exact ⟨v.app X a, ⟨a, rfl⟩, rfl⟩
  have hpush := DFunLike.congr_fun (v.natural_push f) a
  change v.app Y (A.push f a) = Zmod.push f (v.app X a) at hpush
  have hz := (hZ X Y hX hY f x).2 (v.app X a)
  have heq : (m : ZHatModel) =
      inertiaDeg G d f x • ιZ X hX (v.app X a) := by
    rw [← hb, ← ha, hpush]
    exact hz
  apply hm
  apply hdiv (inertiaDeg G d f x) hn m
  refine ⟨ιZ X hX (v.app X a), hva, ?_⟩
  simpa only [natCast_zsmul] using heq.symm

/-- A prime-element formula with an auxiliary inertia degree prime to the
cover's inertia degree provides the missing nonzero reciprocity value. -/
theorem reciprocity_nontrivial_of_auxiliary_inertia
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : IsReciprocity G d hd Zmod ιZ A v f r)
    (x : X.carrier) (ε : ↥(deck G f)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x)) (hε : ε.val x = σ • x)
    (hdeg : ∃ n : ℕ, 0 < n ∧ d σ =
      ((n * DegreeModulation.absoluteDegree G d (f.1 x) : ℕ) : ZHatModel))
    (S : OpenSubgroup G) (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x))
    (hSigma : S.toSubgroup =
      (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure)
    (π : A.obj (quotObj G S S.isOpen))
    (hπ : ιZ _ (quotient_connected G S) (v.app _ π) = 1)
    (hn : 0 < inertiaDeg G d f x)
    (hnd : ¬ (inertiaDeg G d f x : ℤ) ∣
      (inertiaDeg G d (quotientPointMor G S S.isOpen (f.1 x) hS)
        (QuotientGroup.mk 1) : ℤ)) : r ε ≠ 1 := by
  let q := quotientPointMor G S S.isOpen (f.1 x) hS
  have hq : q.1 (QuotientGroup.mk 1) = f.1 x := by
    simp [q, quotientPointMor, quotientPointMap_mk]
  have hval : ιZ Y hf.2.1 (v.app Y (A.push q π)) =
      ((inertiaDeg G d q (QuotientGroup.mk 1) : ℕ) : ZHatModel) := by
    have hn := DFunLike.congr_fun (v.natural_push q) π
    change v.app Y (A.push q π) = Zmod.push q (v.app _ π) at hn
    rw [hn, (hZ _ _ (quotient_connected G S) hf.2.1 q
      (QuotientGroup.mk 1)).2, hπ, nsmul_one]
  have hnot := not_norm_of_integer_valuation d hd Zmod ιZ hZ A v hv
    f hf.1 hf.2.1 x (A.push q π)
    (inertiaDeg G d q (QuotientGroup.mk 1))
    (by simpa only [Int.cast_natCast] using hval) hn hnd
  intro he
  have hformula := hr x ε σ hσ hε hdeg S hS hSigma π hπ
  have hz : (QuotientAddGroup.mk (A.push q π) :
      A.obj Y ⧸ (A.push f).range) = 0 := by
    exact congrArg Multiplicative.toAdd (hformula.symm.trans he)
  exact hnot ((QuotientAddGroup.eq_zero_iff _).mp hz)

end NT0319V2





/- Inline development: NT0319V2R2NormBaseChange.lean. -/

/- New V2 continuation. The unit-representative proof adapts
NT0318PerfectUnitReduction (proof-only scratch), dropping perfectness in
favor of the precise inertia-degree-one hypothesis. -/
namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem inertiaOne_everyClass_has_unitRepresentative
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y)
    (x : X.carrier) (hi : inertiaDeg G d f x = 1) (b : A.obj Y) :
    ∃ (a : A.obj X) (u : A.obj Y), v.app Y u = 0 ∧
      b = A.push f a + u := by
  obtain ⟨V, _, _, _, hV⟩ := hv
  have hval : ιZ Y hY (v.app Y b) ∈ V := by
    rw [← hV Y hY]
    exact ⟨v.app Y b, ⟨b, rfl⟩, rfl⟩
  rw [← hV X hX] at hval
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hval
  let u := b - A.push f a
  refine ⟨a, u, ?_, by simp [u]⟩
  apply (ιZ Y hY).injective
  change ιZ Y hY (v.app Y (b - A.push f a)) = ιZ Y hY 0
  rw [map_sub, map_sub, map_zero]
  have hn := DFunLike.congr_fun (v.natural_push f) a
  change v.app Y (A.push f a) = Zmod.push f (v.app X a) at hn
  have ha' : ιZ X hX (v.app X a) = ιZ Y hY (v.app Y b) := ha
  rw [hn, (hZ X Y hX hY f x).2, hi, one_nsmul, ha', sub_self]

/-- Norms in a commutative square descend to a map of norm quotients.
No Cartesian or Galois condition is needed for its construction. -/
def squareNormQuotientPush (A : GModulation G)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X) (hs : f' ≫ g = h ≫ f) :
    (A.obj Y' ⧸ (A.push f').range) →+ (A.obj Y ⧸ (A.push f).range) :=
  QuotientAddGroup.map _ _ (A.push g) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨A.push h a, ?_⟩
    have he := DFunLike.congr_fun (congrArg A.push hs) a
    simpa only [A.push_comp, AddMonoidHom.comp_apply] using he.symm)

@[simp] theorem squareNormQuotientPush_mk (A : GModulation G)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X) (hs : f' ≫ g = h ≫ f) (b : A.obj Y') :
    squareNormQuotientPush A f f' g h hs (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (A.push g b) := rfl

/-- Unit-norm surjectivity along an unramified base change already
surjects onto every totally ramified norm quotient. -/
theorem squareNormQuotientPush_surjective_of_inertiaOne
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X) (hs : f' ≫ g = h ≫ f)
    (hX : IsConn G X) (hY : IsConn G Y) (hY' : IsConn G Y')
    (x : X.carrier) (hi : inertiaDeg G d f x = 1)
    (y' : Y'.carrier) (hg : Unramified G d hd g y')
    (φ : ↥(deck G g)) (hgen : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = φ ^ k) :
    Function.Surjective (squareNormQuotientPush A f f' g h hs) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | _ b =>
    obtain ⟨a, u, hu, hb⟩ := inertiaOne_everyClass_has_unitRepresentative
      d hd Zmod ιZ hZ A v hv f hX hY x hi b
    obtain ⟨u', _, hu'⟩ := (h18.1 Y' Y hY' hY g y' hg φ hgen).2.2.2 u hu
    refine ⟨QuotientAddGroup.mk u', ?_⟩
    rw [squareNormQuotientPush_mk, hu', hb]
    apply QuotientAddGroup.eq.mpr
    have he : -u + (A.push f a + u) = A.push f a := by abel
    rw [he]
    exact ⟨a, rfl⟩

/-- V2's norm-index equality upgrades this norm map to an isomorphism
whenever the base-changed deck abelianizations have the same size. -/
theorem squareNormQuotientPush_bijective_of_inertiaOne
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X) (hs : f' ≫ g = h ≫ f)
    (hf : IsGaloisMap G f) (hf' : IsGaloisMap G f')
    (hY' : IsConn G Y') (x : X.carrier) (hi : inertiaDeg G d f x = 1)
    (y' : Y'.carrier) (hg : Unramified G d hd g y')
    (φ : ↥(deck G g)) (hgen : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = φ ^ k)
    (hcard : Nat.card (Abelianization ↥(deck G f')) =
      Nat.card (Abelianization ↥(deck G f))) :
    Function.Bijective (squareNormQuotientPush A f f' g h hs) := by
  classical
  letI := normQuotient_finite A h19 f hf
  letI := normQuotient_finite A h19 f' hf'
  letI : Fintype (A.obj Y ⧸ (A.push f).range) := Fintype.ofFinite _
  letI : Fintype (A.obj Y' ⧸ (A.push f').range) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨squareNormQuotientPush_surjective_of_inertiaOne
    d hd Zmod ιZ hZ A v hv h18 f f' g h hs hf.1 hf.2.1 hY'
    x hi y' hg φ hgen, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card,
    (h19 X' Y' f' hf').1, (h19 X Y f hf).1]
  exact hcard

end NT0319V2


/- Inline development: NT0319V2R2CartesianDeck.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {X Y X' Y' : BSet G}
variable (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (h : X' ⟶ X)
variable (hc : IsCartesianSq G X Y X' Y' h f' f g)
include hc

private theorem cartesian_ext (a b : X'.carrier)
    (hh : h.1 a = h.1 b) (hf : f'.1 a = f'.1 b) : a = b := by
  obtain ⟨w, _, hw⟩ := hc.2 (h.1 a) (f'.1 a) (hc.1 a)
  exact (hw a ⟨rfl, rfl⟩).trans (hw b ⟨hh.symm, hf.symm⟩).symm

private noncomputable def cartesianDeckAct (ε : ↥(deck G f)) (w : X'.carrier) : X'.carrier :=
  Classical.choose (hc.2 (ε.val (h.1 w)) (f'.1 w)
    ((ε.property.2 _).trans (hc.1 w)))

private theorem cartesianDeckAct_spec (ε : ↥(deck G f)) (w : X'.carrier) :
    h.1 (cartesianDeckAct f f' g h hc ε w) = ε.val (h.1 w) ∧
    f'.1 (cartesianDeckAct f f' g h hc ε w) = f'.1 w :=
  (Classical.choose_spec (hc.2 (ε.val (h.1 w)) (f'.1 w)
    ((ε.property.2 _).trans (hc.1 w)))).1

private theorem cartesianDeckAct_mul (ε δ : ↥(deck G f)) (w : X'.carrier) :
    cartesianDeckAct f f' g h hc (ε * δ) w =
      cartesianDeckAct f f' g h hc ε (cartesianDeckAct f f' g h hc δ w) := by
  apply cartesian_ext f f' g h hc
  · simp only [cartesianDeckAct_spec, Subgroup.coe_mul, Equiv.Perm.mul_apply]
  · simp only [cartesianDeckAct_spec]

private theorem cartesianDeckAct_one (w : X'.carrier) :
    cartesianDeckAct f f' g h hc 1 w = w := by
  apply cartesian_ext f f' g h hc
  · exact (cartesianDeckAct_spec f f' g h hc 1 w).1
  · exact (cartesianDeckAct_spec f f' g h hc 1 w).2

/-- Deck transformations lift uniquely through an actual Cartesian square. -/
noncomputable def cartesianDeckLift : ↥(deck G f) →* ↥(deck G f') where
  toFun ε := ⟨{
    toFun := cartesianDeckAct f f' g h hc ε
    invFun := cartesianDeckAct f f' g h hc ε⁻¹
    left_inv := fun w => by
      rw [← cartesianDeckAct_mul, inv_mul_cancel, cartesianDeckAct_one]
    right_inv := fun w => by
      rw [← cartesianDeckAct_mul, mul_inv_cancel, cartesianDeckAct_one]
    }, ⟨fun σ w => by
      change cartesianDeckAct f f' g h hc ε (σ • w) =
        σ • cartesianDeckAct f f' g h hc ε w
      apply cartesian_ext f f' g h hc
      · rw [(cartesianDeckAct_spec f f' g h hc ε (σ • w)).1,
          h.2, ε.property.1, h.2, (cartesianDeckAct_spec f f' g h hc ε w).1]
      · rw [(cartesianDeckAct_spec f f' g h hc ε (σ • w)).2,
          f'.2, f'.2, (cartesianDeckAct_spec f f' g h hc ε w).2],
      fun w => (cartesianDeckAct_spec f f' g h hc ε w).2⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    exact cartesianDeckAct_one f f' g h hc
  map_mul' ε δ := by
    apply Subtype.ext
    apply Equiv.ext
    exact cartesianDeckAct_mul f f' g h hc ε δ

@[simp] theorem cartesianDeckLift_fst (ε : ↥(deck G f)) (w : X'.carrier) :
    h.1 ((cartesianDeckLift f f' g h hc ε).val w) = ε.val (h.1 w) :=
  (cartesianDeckAct_spec f f' g h hc ε w).1

/-- The connected Cartesian base change of a Galois cover is Galois. -/
theorem cartesian_isGalois (hf : IsGaloisMap G f)
    (hX' : IsConn G X') (hY' : IsConn G Y') : IsGaloisMap G f' := by
  refine ⟨hX', hY', ?_⟩
  intro a b hab
  obtain ⟨ε, hε, he⟩ := hf.2.2 (h.1 a) (h.1 b) (by rw [hc.1 a, hc.1 b, hab])
  refine ⟨(cartesianDeckLift f f' g h hc ⟨ε, hε⟩).val,
    (cartesianDeckLift f f' g h hc ⟨ε, hε⟩).property, ?_⟩
  apply cartesian_ext f f' g h hc
  · rw [cartesianDeckLift_fst]; exact he
  · exact ((cartesianDeckLift f f' g h hc ⟨ε, hε⟩).property.2 a).trans hab

/-- At connected nonempty base change, the lift is an isomorphism of deck groups. -/
theorem cartesianDeckLift_bijective (hf : IsGaloisMap G f)
    (hX' : IsConn G X') (hY' : IsConn G Y') :
    Function.Bijective (cartesianDeckLift f f' g h hc) := by
  have hsurj : Function.Surjective h.1 := by
    intro a
    obtain ⟨b⟩ := hY'.1
    obtain ⟨σ, hσ⟩ := hf.2.1.2 (g.1 b) (f.1 a)
    obtain ⟨w, hw, _⟩ := hc.2 a (σ • b) (by rw [g.2, hσ])
    exact ⟨w, hw.1⟩
  constructor
  · intro ε δ he
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨w, rfl⟩ := hsurj a
    have hp := congrArg (fun e : ↥(deck G f') => h.1 (e.val w)) he
    simpa only [cartesianDeckLift_fst] using hp
  · intro δ
    obtain ⟨w⟩ := hX'.1
    obtain ⟨ε, hε, he⟩ := hf.2.2 (h.1 w) (h.1 (δ.val w)) (by
      rw [hc.1 w, hc.1 (δ.val w), δ.property.2])
    refine ⟨⟨ε, hε⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro z
    obtain ⟨σ, rfl⟩ := hX'.2 w z
    rw [(cartesianDeckLift f f' g h hc ⟨ε, hε⟩).property.1, δ.property.1]
    congr 1
    apply cartesian_ext f f' g h hc
    · rw [cartesianDeckLift_fst]; exact he
    · exact ((cartesianDeckLift f f' g h hc ⟨ε, hε⟩).property.2 w).trans
        (δ.property.2 w).symm

noncomputable def cartesianDeckEquiv (hf : IsGaloisMap G f)
    (hX' : IsConn G X') (hY' : IsConn G Y') : ↥(deck G f) ≃* ↥(deck G f') :=
  MulEquiv.ofBijective (cartesianDeckLift f f' g h hc)
    (cartesianDeckLift_bijective f f' g h hc hf hX' hY')

 theorem cartesian_deck_abelianization_card (hf : IsGaloisMap G f)
    (hX' : IsConn G X') (hY' : IsConn G Y') :
    Nat.card (Abelianization ↥(deck G f')) = Nat.card (Abelianization ↥(deck G f)) := by
  exact Nat.card_congr ((cartesianDeckEquiv f f' g h hc hf hX' hY').abelianizationCongr.toEquiv.symm)

end NT0319V2


/- Inline development: NT0319V2R2UnramifiedDescent.lean. -/


/- Copied with attribution from NT0317FiniteOrbitDecomposition.lean. -/

/- Adapted from the finite-orbit comparison proof in
   `solutions/Neukirch_ANT_IV_6_Ex11.lean`. -/
namespace NT0317FiniteOrbitDecomposition
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

private noncomputable instance (X : BSet G) : Fintype (orbitIndex G X) :=
  Fintype.ofFinite _

private noncomputable def orbitPartCarrier (X : BSet G) (S : Finset (orbitIndex G X)) :
    SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk _ x : orbitIndex G X) ∈ S}
  smul_mem' g x hx := by
    have h : (Quotient.mk _ (g • x) : orbitIndex G X) = Quotient.mk _ x :=
      Quotient.sound ⟨g, rfl⟩
    change (Quotient.mk _ (g • x) : orbitIndex G X) ∈ S
    rw [h]
    exact hx

private noncomputable def orbitPart (X : BSet G) (S : Finset (orbitIndex G X)) :
    BSet G where
  carrier := orbitPartCarrier X S
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

private def orbitPartInclusion (X : BSet G) (S : Finset (orbitIndex G X)) :
    orbitPart X S ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

private def orbitToPart (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∈ S) :
    orbitSubobject G X o ⟶ orbitPart X S :=
  ⟨fun x => ⟨x.1, by
      change (Quotient.mk _ x.1 : orbitIndex G X) ∈ S
      have h := orbitSubobjectInclusion_orbit G X o x
      change (Quotient.mk _ x.1 : orbitIndex G X) = o at h
      rw [h]
      exact ho⟩,
    fun _ _ => Subtype.ext rfl⟩

private def orbitPartInsertLeft (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitSubobject G X o ⟶ orbitPart X (Finset.cons o S ho) :=
  orbitToPart X (Finset.cons o S ho) o (Finset.mem_cons_self o S)

private def orbitPartInsertRight (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitPart X S ⟶ orbitPart X (Finset.cons o S ho) :=
  ⟨fun x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartInsert_disjoint (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    IsDisjointUnion G (orbitSubobject G X o) (orbitPart X S)
      (orbitPart X (Finset.cons o S ho))
      (orbitPartInsertLeft X S o ho) (orbitPartInsertRight X S o ho) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertLeft, orbitToPart] using congrArg Subtype.val h
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertRight] using congrArg Subtype.val h
  · intro z
    by_cases hz : (Quotient.mk _ z.1 : orbitIndex G X) = o
    · left
      refine ⟨⟨z.1, ?_⟩, Subtype.ext rfl⟩
      exact Quotient.exact (hz.trans (Quotient.out_eq o).symm)
    · right
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      exact (Finset.mem_cons.mp z.2).resolve_left hz
  · intro q y h
    have hq := orbitSubobjectInclusion_orbit G X o q
    have hy : (Quotient.mk _ y.1 : orbitIndex G X) ∈ S := y.2
    apply ho
    have heq : q.1 = y.1 := congrArg Subtype.val h
    change (Quotient.mk _ q.1 : orbitIndex G X) = o at hq
    rw [← heq, hq] at hy
    exact hy

private theorem orbitPart_empty_subsingleton (B : GModulation G) (X : BSet G) :
    Subsingleton (B.obj (orbitPart X ∅)) := by
  constructor
  intro a b
  let E := orbitPart X ∅
  have hempty (x : E.carrier) : False := by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈ (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx
  have hu : IsDisjointUnion G E E E (𝟙 E) (𝟙 E) := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro z; exact False.elim (hempty z)
    · intro x; exact False.elim (hempty x)
  have hs := (B.additive (𝟙 E) (𝟙 E) hu).2 (a, b)
  obtain ⟨c, hc⟩ := hs
  have ha : c = a := by
    have := congrArg Prod.fst hc
    simpa [B.pull_id] using this
  have hb : c = b := by
    have := congrArg Prod.snd hc
    simpa [B.pull_id] using this
  exact ha.symm.trans hb

private noncomputable def orbitPartPullTuple (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    B.obj (orbitPart X S) →
      (∀ o : {o : orbitIndex G X // o ∈ S}, B.obj (orbitSubobject G X o.1)) :=
  fun b o => B.pull (orbitToPart X S o.1 o.2) b

private theorem orbitPartPullTuple_bijective (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    Function.Bijective (orbitPartPullTuple B X S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro a b _
        exact (orbitPart_empty_subsingleton B X).elim a b
      · intro f
        exact ⟨0, by funext o; exact False.elim (Finset.notMem_empty o.1 o.2)⟩
  | @insert o S ho ih =>
      rw [← Finset.cons_eq_insert o S ho]
      let L := orbitPartInsertLeft X S o ho
      let R := orbitPartInsertRight X S o ho
      let split : B.obj (orbitPart X (Finset.cons o S ho)) →
          B.obj (orbitSubobject G X o) × B.obj (orbitPart X S) :=
        fun b => (B.pull L b, B.pull R b)
      have hsplit : Function.Bijective split :=
        B.additive L R (orbitPartInsert_disjoint X S o ho)
      let tail : B.obj (orbitPart X S) →
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) :=
        orbitPartPullTuple B X S
      have htail : Function.Bijective tail := ih
      let pack : B.obj (orbitSubobject G X o) ×
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) →
          (∀ p : {p : orbitIndex G X // p ∈ Finset.cons o S ho},
            B.obj (orbitSubobject G X p.1)) := fun z p =>
        if hpo : p.1 = o then hpo.symm ▸ z.1
        else z.2 ⟨p.1, (Finset.mem_cons.mp p.2).resolve_left hpo⟩
      have hpack : Function.Bijective pack := by
        constructor
        · intro a b hab
          apply Prod.ext
          · have h := congr_fun hab ⟨o, Finset.mem_cons_self o S⟩
            simpa [pack] using h
          · funext p
            have h := congr_fun hab ⟨p.1, Finset.mem_cons_of_mem p.2⟩
            have hne : p.1 ≠ o := fun hp => ho (hp ▸ p.2)
            simpa only [pack, dif_neg hne] using h
        · intro f
          let z0 := f ⟨o, Finset.mem_cons_self o S⟩
          let zS : ∀ p : {p : orbitIndex G X // p ∈ S},
              B.obj (orbitSubobject G X p.1) :=
            fun p => f ⟨p.1, Finset.mem_cons_of_mem p.2⟩
          refine ⟨(z0, zS), ?_⟩
          funext p
          simp only [pack]
          split_ifs with hp
          · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
            subst p
            rfl
          · rfl
      have hcomposite : Function.Bijective
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) :=
        hpack.comp ((Function.bijective_id.prodMap htail).comp hsplit)
      rw [show orbitPartPullTuple B X (Finset.cons o S ho) =
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) from ?_]
      · exact hcomposite
      · funext b p
        simp only [orbitPartPullTuple, split, tail, pack]
        split_ifs with hp
        · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
          subst p
          rfl
        · have hpS : p.1 ∈ S := (Finset.mem_cons.mp p.2).resolve_left hp
          change B.pull (orbitToPart X (Finset.cons o S ho) p.1 p.2) b =
            B.pull (orbitToPart X S p.1 hpS) (B.pull R b)
          have hc : orbitToPart X S p.1 hpS ≫ R =
              orbitToPart X (Finset.cons o S ho) p.1 p.2 := by
            apply Subtype.ext
            rfl
          have hcomp := DFunLike.congr_fun (B.pull_comp (orbitToPart X S p.1 hpS) R) b
          rw [hc] at hcomp
          exact hcomp

private noncomputable def orbitPartFullTo (X : BSet G) : orbitPart X Finset.univ ⟶ X :=
  orbitPartInclusion X Finset.univ

private noncomputable def orbitPartFullFrom (X : BSet G) : X ⟶ orbitPart X Finset.univ :=
  ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartFull_left (X : BSet G) :
    orbitPartFullFrom X ≫ orbitPartFullTo X = 𝟙 X := rfl

private theorem orbitPartFull_right (X : BSet G) :
    orbitPartFullTo X ≫ orbitPartFullFrom X = 𝟙 (orbitPart X Finset.univ) := rfl

private theorem orbitPartFull_pull_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (B.pull (orbitPartFullTo X)) := by
  let f := B.pull (orbitPartFullTo X)
  let g := B.pull (orbitPartFullFrom X)
  have hfg : f.comp g = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullTo X)).comp (B.pull (orbitPartFullFrom X)) = _
    rw [← B.pull_comp, orbitPartFull_right, B.pull_id]
  have hgf : g.comp f = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullFrom X)).comp (B.pull (orbitPartFullTo X)) = _
    rw [← B.pull_comp, orbitPartFull_left, B.pull_id]
  exact ⟨fun a b h => by
      have := congrArg g h
      have ha := DFunLike.congr_fun hgf a
      have hb := DFunLike.congr_fun hgf b
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        ha.symm.trans (this.trans hb),
    fun b => ⟨g b, DFunLike.congr_fun hfg b⟩⟩

noncomputable def allOrbitPullTuple (B : GModulation G) (X : BSet G) :
    B.obj X → (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
  fun b o => B.pull (orbitSubobjectInclusion G X o) b

theorem allOrbitPullTuple_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (allOrbitPullTuple B X) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  let p := B.pull (orbitPartFullTo X)
  let t := orbitPartPullTuple B X Finset.univ
  let drop : (∀ o : {o : orbitIndex G X // o ∈ (Finset.univ : Finset (orbitIndex G X))},
      B.obj (orbitSubobject G X o.1)) →
      (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
    fun a o => a ⟨o, Finset.mem_univ o⟩
  have hdrop : Function.Bijective drop := by
    constructor
    · intro a b h
      funext o
      have := congr_fun h o.1
      simpa only [drop] using this
    · intro a
      exact ⟨fun o => a o.1, by funext o; rfl⟩
  have hc : allOrbitPullTuple B X = fun b => drop (t (p b)) := by
    funext b o
    change B.pull (orbitSubobjectInclusion G X o) b =
      B.pull (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (B.pull (orbitPartFullTo X) b)
    have hp := DFunLike.congr_fun
      (B.pull_comp (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (orbitPartFullTo X)) b
    have hm : orbitToPart X Finset.univ o (Finset.mem_univ o) ≫
        orbitPartFullTo X = orbitSubobjectInclusion G X o := rfl
    rw [hm] at hp
    exact hp
  rw [hc]
  exact hdrop.comp ((orbitPartPullTuple_bijective B X Finset.univ).comp
    (orbitPartFull_pull_bijective B X))

private theorem self_cartesian_of_injective {X Z : BSet G} (i : X ⟶ Z)
    (hi : Function.Injective i.1) :
    IsCartesianSq G X Z X X (𝟙 X) (𝟙 X) i i := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a b hab
  exact ⟨a, ⟨rfl, hi hab ▸ rfl⟩, fun w hw => hw.1⟩

theorem pull_push_self_of_injective (B : GModulation G) {X Z : BSet G}
    (i : X ⟶ Z) (hi : Function.Injective i.1) :
    (B.pull i).comp (B.push i) = AddMonoidHom.id _ := by
  have hm := B.mackey (𝟙 X) (𝟙 X) i i (self_cartesian_of_injective i hi)
  symm
  simpa only [B.pull_id, B.push_id, AddMonoidHom.comp_id,
    AddMonoidHom.id_comp] using hm

private theorem orbitPart_empty_map (B : GModulation G) (X Y : BSet G)
    (f : orbitPart X ∅ ⟶ Y) (a : B.obj (orbitPart X ∅)) :
    B.push f a = 0 := by
  have ha : a = 0 := (orbitPart_empty_subsingleton B X).elim a 0
  rw [ha, map_zero]

private def orbitPartEmptyTo (X Y : BSet G) : orbitPart X ∅ ⟶ Y :=
  ⟨fun x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx),
    fun _ x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx)⟩

private theorem disjoint_cartesian_empty (X : BSet G) {L R Z : BSet G}
    (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) :
    IsCartesianSq G R Z (orbitPart X ∅) L
      (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i := by
  refine ⟨fun x => False.elim (by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
        (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx), ?_⟩
  intro a b hab
  exact False.elim (h b a hab.symm)

theorem pull_push_disjoint_eq_zero (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) (a : B.obj R) :
    B.pull i (B.push j a) = 0 := by
  have hm := DFunLike.congr_fun
    (B.mackey (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i
      (disjoint_cartesian_empty X i j h)) a
  change B.push (orbitPartEmptyTo X L) (B.pull (orbitPartEmptyTo X R) a) =
    B.pull i (B.push j a) at hm
  rw [orbitPart_empty_map B X L _] at hm
  exact hm.symm

theorem allOrbitPullTuple_push_self (B : GModulation G) (X : BSet G)
    (o : orbitIndex G X) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X o)
      (B.push (orbitSubobjectInclusion G X o) a) = a :=
  DFunLike.congr_fun
    (pull_push_self_of_injective B (orbitSubobjectInclusion G X o)
      (orbitSubobjectInclusion_injective G X o)) a

theorem allOrbitPullTuple_push_other (B : GModulation G) (X : BSet G)
    (o p : orbitIndex G X) (h : p ≠ o) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X p)
      (B.push (orbitSubobjectInclusion G X o) a) = 0 := by
  apply pull_push_disjoint_eq_zero B X
  intro x y heq
  apply h
  have hx := orbitSubobjectInclusion_orbit G X p x
  have hy := orbitSubobjectInclusion_orbit G X o y
  change (Quotient.mk _ x.1 : orbitIndex G X) = p at hx
  change (Quotient.mk _ y.1 : orbitIndex G X) = o at hy
  rw [← hx, ← hy]
  exact congrArg (fun z : X.carrier => (Quotient.mk _ z : orbitIndex G X)) heq

theorem sum_orbit_push (B : GModulation G) (X : BSet G) (a : B.obj X) :
    ∑ o : orbitIndex G X,
      B.push (orbitSubobjectInclusion G X o)
        (B.pull (orbitSubobjectInclusion G X o) a) = a := by
  apply (allOrbitPullTuple_bijective B X).1
  funext p
  change B.pull (orbitSubobjectInclusion G X p) _ = _
  rw [map_sum, Finset.sum_eq_single p]
  · exact allOrbitPullTuple_push_self B X p _
  · intro o _ h
    exact allOrbitPullTuple_push_other B X o p (Ne.symm h) _
  · simp

end NT0317FiniteOrbitDecomposition

/- Copied with attribution from NT0317FiniteMackeyTrace.lean. -/

/-! Finite disjoint-union form of Mackey base change.
The orbit decomposition used here is adapted, with attribution preserved,
from NT0314 and the NT0310 standalone solution. -/
namespace NT0317FiniteMackeyTrace
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

noncomputable def copies (ι : Type u) [Finite ι] (X : BSet G) : BSet G where
  carrier := ι × X.carrier
  act := { smul := fun g x => (x.1, g • x.2)
           one_smul := fun x => Prod.ext rfl (one_smul G x.2)
           mul_smul := fun g h x => Prod.ext rfl (mul_smul g h x.2) }
  cont x := by
    change IsOpen {g : G | (x.1, g • x.2) = x}
    have he : {g : G | (x.1, g • x.2) = x} = {g : G | g • x.2 = x.2} := by
      ext g
      change (x.1, g • x.2) = (x.1, x.2) ↔ _
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    rw [he]
    exact X.cont x.2

def copyInclusion {ι : Type u} [Finite ι] (X : BSet G) (i : ι) :
    X ⟶ copies ι X := ⟨fun x => (i, x), fun _ _ => rfl⟩

theorem copy_pull_ext {ι : Type u} [Finite ι] (A : GModulation G)
    (X : BSet G) {a b : A.obj (copies ι X)}
    (h : ∀ i, A.pull (copyInclusion X i) a = A.pull (copyInclusion X i) b) : a = b := by
  apply (NT0317FiniteOrbitDecomposition.allOrbitPullTuple_bijective A (copies ι X)).1
  funext o
  let i : ι := o.out.1
  have hindex (x : (orbitSubobject G (copies ι X) o).carrier) : x.1.1 = i := by
    obtain ⟨g, hg⟩ := x.2
    exact (congrArg Prod.fst hg).symm
  let q : orbitSubobject G (copies ι X) o ⟶ X :=
    ⟨fun x => x.1.2, fun _ _ => rfl⟩
  have hq : q ≫ copyInclusion X i = orbitSubobjectInclusion G (copies ι X) o := by
    apply Subtype.ext
    funext x
    exact Prod.ext (hindex x).symm rfl
  change A.pull (orbitSubobjectInclusion G (copies ι X) o) a =
    A.pull (orbitSubobjectInclusion G (copies ι X) o) b
  rw [← hq, A.pull_comp]
  exact congrArg (A.pull q) (h i)

theorem sum_copy_push_pull {ι : Type u} [Fintype ι] (A : GModulation G)
    (X : BSet G) (a : A.obj (copies ι X)) :
    ∑ i, A.push (copyInclusion X i) (A.pull (copyInclusion X i) a) = a := by
  classical
  apply copy_pull_ext A X
  intro j
  rw [map_sum, Finset.sum_eq_single j]
  · exact DFunLike.congr_fun
      (NT0317FiniteOrbitDecomposition.pull_push_self_of_injective A
        (copyInclusion X j) (by intro x y h; exact congrArg Prod.snd h)) _
  · intro i _ hij
    apply NT0317FiniteOrbitDecomposition.pull_push_disjoint_eq_zero A X
    intro x y h
    exact hij (congrArg Prod.fst h).symm
  · simp

def familyMor {ι : Type u} [Finite ι] {X Y : BSet G} (f : ι → (X ⟶ Y)) :
    copies ι X ⟶ Y := ⟨fun x => (f x.1).1 x.2, fun g x => (f x.1).2 g x.2⟩

theorem copy_family {ι : Type u} [Finite ι] {X Y : BSet G}
    (f : ι → (X ⟶ Y)) (i : ι) : copyInclusion X i ≫ familyMor f = f i := rfl

/-- A finite decomposition of the Cartesian square gives the undivided
Mackey sum. No refinement or fibre-cardinality factor is introduced. -/
theorem mackey_family {ι : Type u} [Fintype ι] (A : GModulation G)
    {X Y P Q : BSet G} (f : X ⟶ Y) (g : Q ⟶ Y)
    (left : ι → (P ⟶ X)) (right : ι → (P ⟶ Q))
    (hcart : IsCartesianSq G X Y (copies ι P) Q
      (familyMor left) (familyMor right) f g) (a : A.obj X) :
    A.pull g (A.push f a) = ∑ i, A.push (right i) (A.pull (left i) a) := by
  have hm := DFunLike.congr_fun (A.mackey _ _ _ _ hcart) a
  change A.push (familyMor right) (A.pull (familyMor left) a) =
    A.pull g (A.push f a) at hm
  rw [← hm, ← sum_copy_push_pull A P (A.pull (familyMor left) a), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp := DFunLike.congr_fun (A.push_comp (copyInclusion P i) (familyMor right))
    (A.pull (copyInclusion P i) (A.pull (familyMor left) a))
  have hq := DFunLike.congr_fun (A.pull_comp (copyInclusion P i) (familyMor left)) a
  rw [copy_family] at hp hq
  simp only [AddMonoidHom.comp_apply] at hp hq
  exact hp.symm.trans (congrArg (A.push (right i)) hq.symm)

end NT0317FiniteMackeyTrace

namespace NT0317FiniteMackeyTrace
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem deck_eval_injective {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (x : X.carrier) :
    Function.Injective (fun e : ↥(deck G f) => e.val x) := by
  intro e e' he
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨g, rfl⟩ := hX.2 x z
  exact (e.2.1 g x).trans ((congrArg (g • ·) he).trans (e'.2.1 g x).symm)

/-- A split pullback of a Galois map is the disjoint union indexed by its
actual deck transformations. -/
theorem galois_split_cartesian {X Y Q : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (g : Q ⟶ Y) (h : Q ⟶ X) (hh : h ≫ f = g) :
    IsCartesianSq G X Y (copies ↥(deck G f) Q) Q
      (familyMor (fun e => h ≫ deckMor G f e))
      (familyMor (fun _ : ↥(deck G f) => 𝟙 Q)) f g := by
  constructor
  · intro w
    change f.1 (w.1.val (h.1 w.2)) = g.1 w.2
    rw [w.1.2.2]
    exact congrArg (fun m : Q ⟶ Y => m.1 w.2) hh
  · intro a b hab
    have hfib : f.1 (h.1 b) = f.1 a := by
      exact (congrArg (fun m : Q ⟶ Y => m.1 b) hh).trans hab.symm
    obtain ⟨e, he, hea⟩ := hf.2.2 (h.1 b) a hfib
    refine ⟨(⟨e, he⟩, b), ⟨hea, rfl⟩, ?_⟩
    intro w hw
    apply Prod.ext
    · apply deck_eval_injective f hf.1 (h.1 b)
      change w.1.val (h.1 b) = e (h.1 b)
      have hwb : w.2 = b := hw.2
      have hwa : w.1.val (h.1 w.2) = a := hw.1
      rw [hwb] at hwa
      exact hwa.trans hea.symm
    · exact hw.2

/-- The unscaled norm comparison after any split Galois base change. -/
theorem pull_push_galois_split (A : GModulation G)
    {X Y Q : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (g : Q ⟶ Y) (h : Q ⟶ X) (hh : h ≫ f = g) (a : A.obj X) :
    letI : Fintype ↥(deck G f) := Fintype.ofFinite _
    A.pull g (A.push f a) =
      ∑ e : ↥(deck G f), A.pull (h ≫ deckMor G f e) a := by
  classical
  letI : Fintype ↥(deck G f) := Fintype.ofFinite _
  have hm := mackey_family A f g (fun e => h ≫ deckMor G f e)
    (fun _ : ↥(deck G f) => 𝟙 Q) (galois_split_cartesian f hf g h hh) a
  simpa only [A.push_id, AddMonoidHom.id_apply] using hm

/-- Finite Galois trace in an arbitrary modulation, derived only from
additivity and Mackey base change. -/
theorem pull_push_galois (A : GModulation G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (a : A.obj X) :
    letI : Fintype ↥(deck G f) := Fintype.ofFinite _
    A.pull f (A.push f a) = ∑ e : ↥(deck G f), A.pull (deckMor G f e) a := by
  simpa only [Category.id_comp] using
    pull_push_galois_split A f hf f (𝟙 X) (Category.id_comp f) a

end NT0317FiniteMackeyTrace


namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pull_injective_of_unramified_cyclic
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hunram : Unramified G d hd f x)
    (φ : ↥(deck G f))
    (hgen : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k) :
    Function.Injective (A.pull f) := by
  have hunit := (h18.1 X Y hf.1 hf.2.1 f x hunram φ hgen).1
  have hpullv (b : A.obj Y) :
      ιZ X hf.1 (v.app X (A.pull f b)) =
        ιZ Y hf.2.1 (v.app Y b) := by
    have hn := DFunLike.congr_fun (v.natural_pull f) b
    change v.app X (A.pull f b) = Zmod.pull f (v.app Y b) at hn
    have hz := (hZ X Y hf.1 hf.2.1 f x).1 (v.app Y b)
    rw [hunram, one_nsmul] at hz
    rw [hn]
    exact hz
  intro a b hab
  apply sub_eq_zero.mp
  have hpull : A.pull f (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hvb : v.app Y (a - b) = 0 := by
    apply (ιZ Y hf.2.1).injective
    have h := hpullv (a - b)
    rw [hpull, map_zero] at h
    simpa using h.symm
  exact hunit (a - b) hvb hpull

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19


namespace NT0317CyclicPushPull
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Mackey and injective restriction force the degree formula for an
unramified cyclic cover; no cohomological axiom is imposed on the modulation. -/
theorem push_pull_unramified_cyclic
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hyp : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hunram : Unramified G d hd f x)
    (φ : ↥(deck G f)) (hφ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k)
    (b : A.obj Y) :
    A.push f (A.pull f b) = Nat.card ↥(deck G f) • b := by
  classical
  letI : Fintype ↥(deck G f) := Fintype.ofFinite _
  apply Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.pull_injective_of_unramified_cyclic G
    d hd Zmod ιZ hZ A v hyp f hf x hunram φ hφ
  rw [NT0317FiniteMackeyTrace.pull_push_galois A f hf]
  have hfix (e : ↥(deck G f)) : A.pull (deckMor G f e) (A.pull f b) = A.pull f b := by
    have he : deckMor G f e ≫ f = f := by
      apply Subtype.ext
      funext z
      exact e.2.2 z
    have hc := DFunLike.congr_fun (A.pull_comp (deckMor G f e) f) b
    rw [he] at hc
    exact hc.symm
  simp only [hfix, map_nsmul, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]

end NT0317CyclicPushPull


/- Inline development: NT0319V2R2MixedDescent.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem unramified_invariant_is_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hu : Unramified G d hd f x)
    (σ : ↥(deck G f)) (hσ : ∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σ ^ k)
    (a : A.obj X) (ha : A.pull (deckMor G f σ) a = a) :
    ∃ b : A.obj Y, A.pull f b = a := by
  obtain ⟨V, _, _, _, hV⟩ := hv
  have hval : ιZ X hf.1 (v.app X a) ∈ V := by
    rw [← hV X hf.1]
    exact ⟨v.app X a, ⟨a, rfl⟩, rfl⟩
  rw [← hV Y hf.2.1] at hval
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hval
  have hb' : ιZ Y hf.2.1 (v.app Y b) = ιZ X hf.1 (v.app X a) := hb
  have huval : v.app X (a - A.pull f b) = 0 := by
    apply (ιZ X hf.1).injective
    have hn := DFunLike.congr_fun (v.natural_pull f) b
    change v.app X (A.pull f b) = Zmod.pull f (v.app Y b) at hn
    rw [map_sub, map_sub, hn, (hZ X Y hf.1 hf.2.1 f x).1, hu,
      one_nsmul, hb', sub_self, map_zero]
  have hfix : A.pull (deckMor G f σ) (a - A.pull f b) - (a - A.pull f b) = 0 := by
    have he : deckMor G f σ ≫ f = f := by
      apply Subtype.ext; funext z; exact σ.property.2 z
    have hp := DFunLike.congr_fun (A.pull_comp (deckMor G f σ) f) b
    rw [he] at hp
    change A.pull f b = A.pull (deckMor G f σ) (A.pull f b) at hp
    rw [map_sub, ha, ← hp, sub_self]
  obtain ⟨c, _, hc⟩ :=
    ((h18.1 X Y hf.1 hf.2.1 f x hu σ hσ).2.1 _ huval).mp hfix
  refine ⟨b + c, ?_⟩
  rw [map_add, hc]
  abel

/-- The all-Galois kernel clause forces cyclic Hilbert-90 exactness
inside a lower norm image, even when the lower map is ramified. -/
theorem normImage_cyclic_exact
    (A : GModulation G) (h19 : IV_6_ex19.Hyp19All G A)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsGaloisMap G (f ≫ g)) (hg : IsGaloisMap G g)
    (σ : ↥(deck G g)) (hσ : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σ ^ k)
    (b : A.obj Y) (hb : b ∈ (A.push f).range) (hz : A.push g b = 0) :
    ∃ c : A.obj X, A.pull (deckMor G g σ) (A.push f c) - A.push f c = b := by
  obtain ⟨a, rfl⟩ := hb
  obtain ⟨δ, hδ⟩ := deckTowerProjection_surjective G f g hfg hg σ
  let D : A.obj X →+ A.obj Y :=
    ((A.pull (deckMor G g σ)) - AddMonoidHom.id _).comp (A.push f)
  have hle : (A.push (f ≫ g)).ker ≤ D.range.comap (A.push f) := by
    rw [(h19 X Z (f ≫ g) hfg).2]
    apply iSup_le
    intro ε
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := hσ (deckTowerProjection G f g hfg hg ε)
    have hproj : deckTowerProjection G f g hfg hg (δ ^ k) =
        deckTowerProjection G f g hfg hg ε := by rw [map_pow, hδ, hk]
    have heq : A.push f (A.pull (deckMor G (f ≫ g) ε) z - z) =
        A.push f (A.pull (deckMor G (f ≫ g) (δ ^ k)) z - z) := by
      rw [map_sub, map_sub, ← deck_pull_lower_push G A f g hfg hg,
        ← deck_pull_lower_push G A f g hfg hg, hproj]
    change A.push f (A.pull (deckMor G (f ≫ g) ε) z - z) ∈ D.range
    rw [heq]
    have hmemb : A.pull (deckMor G (f ≫ g) (δ ^ k)) z - z ∈
        ((A.pull (deckMor G (f ≫ g) (δ ^ k))) - AddMonoidHom.id (A.obj X)).range :=
      ⟨z, rfl⟩
    have hm := IV_6_ex19.range_pull_deckMor_pow_sub_one_le A (f ≫ g) δ k hmemb
    obtain ⟨w, hw⟩ := hm
    refine ⟨w, ?_⟩
    change A.pull (deckMor G g σ) (A.push f w) - A.push f w = _
    rw [← hδ, deck_pull_lower_push G A f g hfg hg, ← map_sub]
    exact congrArg (A.push f) hw
  have ha : a ∈ (A.push (f ≫ g)).ker := by
    change A.push (f ≫ g) a = 0
    rw [A.push_comp]
    exact hz
  exact hle ha

/-- Descent along the unramified side forces a norm-quotient comparison
which is injective, and killed by the unramified degree, to be trivial.
This is the mixed-square consequence of Hyp19All's full kernel clause. -/
theorem mixed_square_normQuotient_subsingleton
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X) (hs : f' ≫ g = h ≫ f)
    (hfg : IsGaloisMap G (f' ≫ g)) (hg : IsGaloisMap G g)
    (y' : Y'.carrier) (hu : Unramified G d hd g y')
    (σ : ↥(deck G g)) (hσ : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σ ^ k)
    (hinj : Function.Injective (squareNormQuotientPush A f f' g h hs))
    (hkill : ∀ b : A.obj Y, Nat.card ↥(deck G g) • b ∈ (A.push f).range) :
    Subsingleton (A.obj Y' ⧸ (A.push f').range) := by
  have hz : ∀ q : A.obj Y' ⧸ (A.push f').range, q = 0 := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hnormdiff : A.push g (A.pull (deckMor G g σ) b - b) = 0 := by
      have he : deckMor G g σ⁻¹ ≫ g = g := by
        apply Subtype.ext; funext z; exact σ⁻¹.property.2 z
      have hp := modulation_pull_iso_push G A (𝟙 Y')
        (deckMor G g σ) (deckMor G g σ⁻¹)
        (deckMor_inv_left G g σ) (deckMor_inv_right G g σ) b
      rw [A.push_id] at hp
      change A.pull (deckMor G g σ) b = A.push (deckMor G g σ⁻¹) b at hp
      rw [map_sub, hp]
      have hn := DFunLike.congr_fun (A.push_comp (deckMor G g σ⁻¹) g) b
      rw [he] at hn
      change A.push g b = A.push g (A.push (deckMor G g σ⁻¹) b) at hn
      rw [← hn, sub_self]
    have hdiff : A.pull (deckMor G g σ) b - b ∈ (A.push f').range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      apply hinj
      rw [squareNormQuotientPush_mk, map_zero, hnormdiff]
      rfl
    obtain ⟨c, hc⟩ := normImage_cyclic_exact A h19 f' g hfg hg σ hσ
      _ hdiff hnormdiff
    have hfix : A.pull (deckMor G g σ) (b - A.push f' c) = b - A.push f' c := by
      rw [map_sub]
      have hc' : A.pull (deckMor G g σ) (A.push f' c) - A.push f' c =
        A.pull (deckMor G g σ) b - b := hc
      calc
        _ = (A.pull (deckMor G g σ) b - b) -
            (A.pull (deckMor G g σ) (A.push f' c) - A.push f' c) +
            (b - A.push f' c) := by abel
        _ = _ := by rw [hc']; abel
    obtain ⟨a, ha⟩ := unramified_invariant_is_pull d hd Zmod ιZ hZ A v hv h18
      g hg y' hu σ hσ _ hfix
    have hclass : (QuotientAddGroup.mk b : A.obj Y' ⧸ (A.push f').range) =
        QuotientAddGroup.mk (A.pull g a) := by
      apply QuotientAddGroup.eq.mpr
      rw [ha]
      have heq : -b + (b - A.push f' c) = A.push f' (-c) := by rw [map_neg]; abel
      rw [heq]
      exact ⟨-c, rfl⟩
    rw [hclass]
    apply hinj
    rw [squareNormQuotientPush_mk, map_zero,
      NT0317CyclicPushPull.push_pull_unramified_cyclic
        d hd Zmod ιZ hZ A v h18 g hg y' hu σ hσ a]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hkill a)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- A connected Cartesian square with totally ramified bottom map and
unramified vertical map of the same degree cannot have a nontrivial
norm quotient under the all-Galois kernel clause. -/
theorem mixed_square_push_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y X' Y' : BSet G} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (h : X' ⟶ X)
    (hc : IsCartesianSq G X Y X' Y' h f' f g)
    (hf : IsGaloisMap G f) (hX' : IsConn G X') (hY' : IsConn G Y')
    (hfg : IsGaloisMap G (f' ≫ g)) (hg : IsGaloisMap G g)
    (x : X.carrier) (hi : inertiaDeg G d f x = 1)
    (y' : Y'.carrier) (hu : Unramified G d hd g y')
    (σ : ↥(deck G g)) (hσ : ∀ ε : ↥(deck G g), ∃ k : ℕ, ε = σ ^ k)
    (hdeg : Nat.card ↥(deck G g) = Nat.card {a : X.carrier // f.1 a = f.1 x}) :
    Function.Surjective (A.push f) := by
  have hs : f' ≫ g = h ≫ f := by
    apply Subtype.ext; funext w; exact (hc.1 w).symm
  have hf' := cartesian_isGalois f f' g h hc hf hX' hY'
  have hbij := squareNormQuotientPush_bijective_of_inertiaOne
    d hd Zmod ιZ hZ A v hv h18 h19 f f' g h hs hf hf' hY' x hi y' hu σ hσ
    (cartesian_deck_abelianization_card f f' g h hc hf hX' hY')
  letI := mixed_square_normQuotient_subsingleton d hd Zmod ιZ hZ A v hv h18 h19
    f f' g h hs hfg hg y' hu σ hσ hbij.1 (by
      intro b
      rw [hdeg]
      exact h18.2 X Y f hf (f.1 x) b)
  intro b
  have hz : (QuotientAddGroup.mk b : A.obj Y ⧸ (A.push f).range) = 0 := by
    obtain ⟨q, hq⟩ := hbij.2 (QuotientAddGroup.mk b)
    rw [← hq, Subsingleton.elim q 0, map_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

end NT0319V2




/- Inline development: NT0319V2R2DegreeCover.lean. -/

/- The point degree-image helpers are copied with attribution from
NT0317Open (already inlined privately in the verified core). -/
namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
theorem point_dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
    Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

theorem point_dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := by
      have h11 := hd 1 1
      rw [one_mul] at h11
      exact add_left_cancel (a := d 1) (by simpa using h11.symm)
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [point_dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero H.index_ne_zero_of_finite hdvd


def pointDegreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) :
    Additive ↥(MulAction.stabilizer G y) →+ dImg G d y where
  toFun σ := ⟨d σ.toMul.val, AddSubgroup.subset_closure ⟨σ.toMul.val, σ.toMul.property, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    have he := hd 1 1
    rw [one_mul] at he
    exact add_left_cancel (a := d 1) (by simpa using he.symm)
  map_add' σ τ := Subtype.ext (hd σ.toMul.val τ.toMul.val)

theorem pointDegreeHom_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) : Function.Surjective (pointDegreeHom G d hd y) := by
  intro z
  obtain ⟨σ, hσ, he⟩ := (point_dImg_eq_image G d hd y).le z.property
  exact ⟨Additive.ofMul ⟨σ, hσ⟩, Subtype.ext he⟩

noncomputable def pointResidue (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier)
    (n : ℕ) (hn : 0 < n) : ↥(MulAction.stabilizer G y) →* Multiplicative (ZMod n) :=
  ((zHatReduction n hn).toAddMonoidHom.comp
    ((divideB (dImg G d y) (point_dImg_index_ne_zero G d hd hd_surj y)).comp
      (pointDegreeHom G d hd y))).toMultiplicative

theorem pointResidue_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier)
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (pointResidue G d hd hd_surj y n hn) := by
  intro z
  obtain ⟨w, hw⟩ := NT0315Profinite.zHatReduction_surjective n hn z.toAdd
  obtain ⟨b, hb⟩ := divideB_surjective (dImg G d y)
    (point_dImg_index_ne_zero G d hd hd_surj y) w
  obtain ⟨σ, hσ⟩ := pointDegreeHom_surjective G d hd y b
  refine ⟨σ.toMul, ?_⟩
  change zHatReduction n hn (divideB (dImg G d y)
    (point_dImg_index_ne_zero G d hd hd_surj y) (pointDegreeHom G d hd y σ)) = z.toAdd
  rw [hσ, hb, hw]

 theorem pointResidue_eq_one_iff (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier)
    (n : ℕ) (hn : 0 < n) (σ : ↥(MulAction.stabilizer G y)) :
    pointResidue G d hd hd_surj y n hn σ = 1 ↔
      d σ.val ∈ (modelMul (n * (dImg G d y).index)).range := by
  let B := dImg G d y
  have hB := point_dImg_index_ne_zero G d hd hd_surj y
  let z : B := pointDegreeHom G d hd y (Additive.ofMul σ)
  change zHatReduction n hn (divideB B hB z) = 0 ↔ _
  have hs : NT0315Profinite.zHatMulNat B.index (divideB B hB z) =
      modelZHatEquiv (d σ.val) := divideB_spec B hB z
  change divideB B hB z ∈ (zHatReduction n hn).toAddMonoidHom.ker ↔ _
  rw [← NT0315Profinite.zHatMulNat_range_eq_ker_reduction n hn]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨modelZHatEquiv.symm w, ?_⟩
    change (n * B.index) • modelZHatEquiv.symm w = d σ.val
    apply modelZHatEquiv.injective
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply, ← hs, ← hw]
    simp only [NT0315Profinite.zHatMulNat_apply, mul_nsmul]
    rfl
  · rintro ⟨w, hw⟩
    refine ⟨modelZHatEquiv w, ?_⟩
    apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
    rw [hs, ← hw, modelMul_apply, map_nsmul]
    simp only [NT0315Profinite.zHatMulNat_apply, mul_nsmul]
    rfl

def degreeHom (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := by
    change d 1 = 0
    have he := hd 1 1
    rw [one_mul] at he
    exact add_left_cancel (a := d 1) (by simpa using he.symm)
  map_mul' := hd

noncomputable def pointUnramifiedSubgroup (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) (n : ℕ) : Subgroup G :=
  MulAction.stabilizer G y ⊓
    ((modelMul (n * (dImg G d y).index)).range.toSubgroup.comap (degreeHom G d hd))

 theorem pointUnramifiedSubgroup_le (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) (n : ℕ) :
    pointUnramifiedSubgroup G d hd y n ≤ MulAction.stabilizer G y := inf_le_left

 theorem pointUnramifiedSubgroup_normalized (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) (n : ℕ) :
    MulAction.stabilizer G y ≤ Subgroup.normalizer (pointUnramifiedSubgroup G d hd y n) := by
  apply le_trans (le_inf (MulAction.stabilizer G y).le_normalizer (by
    rw [Subgroup.normalizer_eq_top]
    exact le_top)) Subgroup.inf_normalizer_le_normalizer_inf

 theorem pointUnramifiedSubgroup_index (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier)
    (n : ℕ) (hn : 0 < n) :
    (pointUnramifiedSubgroup G d hd y n).relIndex (MulAction.stabilizer G y) = n := by
  have heq : (pointUnramifiedSubgroup G d hd y n).subgroupOf (MulAction.stabilizer G y) =
      (pointResidue G d hd hd_surj y n hn).ker := by
    ext σ
    change (σ.val ∈ MulAction.stabilizer G y ∧
      d σ.val ∈ (modelMul (n * (dImg G d y).index)).range) ↔
      pointResidue G d hd hd_surj y n hn σ = 1
    rw [and_iff_right σ.property]
    exact (pointResidue_eq_one_iff G d hd hd_surj y n hn σ).symm
  change ((pointUnramifiedSubgroup G d hd y n).subgroupOf _).index = n
  rw [heq, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _
    (pointResidue_surjective G d hd hd_surj y n hn)]
  exact (Nat.card_congr (Equiv.ofBijective
    (fun x : (⊤ : Subgroup (Multiplicative (ZMod n))) => x.val)
    ⟨Subtype.val_injective, fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩⟩)).trans
    (Nat.card_zmod n)

 theorem pointUnramifiedSubgroup_isOpen (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) (n : ℕ) (hn : 0 < n) :
    IsOpen (pointUnramifiedSubgroup G d hd y n : Set G) := by
  let k := n * (dImg G d y).index
  have hk : k ≠ 0 := mul_ne_zero hn.ne' (point_dImg_index_ne_zero G d hd hd_surj y)
  have hcont : Continuous (modelZPEquiv : ZHatModel → ZP Set.univ) :=
    continuous_pi (fun p => continuous_apply p.1)
  have hr : IsOpen ((modelMul k).range : Set ZHatModel) := by
    have he : ((modelMul k).range : Set ZHatModel) =
        modelZPEquiv ⁻¹' Set.range (fun z : ZP Set.univ => k • z) := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨modelZPEquiv w, (map_nsmul modelZPEquiv k w).symm⟩
      · rintro ⟨w, hw⟩
        refine ⟨modelZPEquiv.symm w, modelZPEquiv.injective ?_⟩
        rw [modelMul_apply, map_nsmul, modelZPEquiv.apply_symm_apply]
        exact hw
    rw [he]
    exact (zp_nsmul_range_isOpen k hk).preimage hcont
  exact (Y.cont y).inter (hr.preimage hd_cont)

 theorem pointUnramifiedSubgroup_contains_inertia (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {Y : BSet G} (y : Y.carrier) (n : ℕ) :
    inertiaSub G d hd y ≤ pointUnramifiedSubgroup G d hd y n := by
  intro σ hσ
  refine ⟨hσ.2, ?_⟩
  change d σ ∈ (modelMul (n * (dImg G d y).index)).range
  rw [show d σ = 0 from hσ.1]
  exact AddSubgroup.zero_mem _

end NT0319V2


/- Inline development: NT0319V2R2MixedCover.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem quotient_one_stabilizer (M : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ M) = M := by
  ext σ
  change σ • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1 ↔ σ ∈ M
  simp [QuotientGroup.eq]

/-- Connectedness of the actual coset pullback follows from equality of
degree images; the correction lives in the source stabilizer. -/
theorem inertiaOne_mixed_cartesian
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hi : inertiaDeg G d f x = 1)
    (M : Subgroup G) (hMo : IsOpen (M : Set G))
    (hMJ : M ≤ MulAction.stabilizer G (f.1 x))
    (hIM : inertiaSub G d hd (f.1 x) ≤ M) :
    let E := MulAction.stabilizer G x ⊓ M
    let hEo : IsOpen (E : Set G) := (X.cont x).inter hMo
    let W := quotObj G E hEo
    let Z := quotObj G M hMo
    let h : W ⟶ X := quotientPointMor G E hEo x inf_le_left
    let g : Z ⟶ Y := quotientPointMor G M hMo (f.1 x) hMJ
    let f' : W ⟶ Z := quotientPointMor G E hEo (QuotientGroup.mk 1)
      (by
        change E ≤ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ M)
        rw [quotient_one_stabilizer M]
        exact inf_le_right)
    IsCartesianSq G X Y W Z h f' f g := by
  dsimp only
  let E := MulAction.stabilizer G x ⊓ M
  let hEo : IsOpen (E : Set G) := (X.cont x).inter hMo
  let W := quotObj G E hEo
  let Z := quotObj G M hMo
  let h : W ⟶ X := quotientPointMor G E hEo x inf_le_left
  let g : Z ⟶ Y := quotientPointMor G M hMo (f.1 x) hMJ
  let f' : W ⟶ Z := quotientPointMor G E hEo (QuotientGroup.mk 1)
    (by
        change E ≤ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ M)
        rw [quotient_one_stabilizer M]
        exact inf_le_right)
  change IsCartesianSq G X Y W Z h f' f g
  have hD : dImg G d x = dImg G d (f.1 x) := by
    apply le_antisymm
    · apply AddSubgroup.closure_mono
      exact Set.image_mono (stabilizer_le_map G f x)
    · exact AddSubgroup.relIndex_eq_one.mp hi
  constructor
  · intro w
    induction w using QuotientGroup.induction_on with
    | _ σ =>
      change f.1 (σ • x) = (σ * 1) • f.1 x
      rw [f.2, mul_one]
  · intro a b hab
    induction b using QuotientGroup.induction_on with
    | _ σ =>
      change f.1 a = σ • f.1 x at hab
      obtain ⟨τ, hτ⟩ := hf.1.2 x a
      have hk : τ⁻¹ * σ ∈ MulAction.stabilizer G (f.1 x) := by
        change (τ⁻¹ * σ) • f.1 x = f.1 x
        rw [mul_smul, ← hab, ← hτ, f.2, inv_smul_smul]
      have hdk : d (τ⁻¹ * σ) ∈ dImg G d x := by
        rw [hD]
        exact AddSubgroup.subset_closure ⟨_, hk, rfl⟩
      obtain ⟨l, hl, hdl⟩ := (point_dImg_eq_image G d hd x).le hdk
      have hdiff : l⁻¹ * (τ⁻¹ * σ) ∈ M := by
        apply hIM
        refine ⟨?_, ?_⟩
        · change d (l⁻¹ * (τ⁻¹ * σ)) = 0
          have h1 : d 1 = 0 := by
            have hh := hd 1 1
            rw [one_mul] at hh
            exact add_left_cancel (a := d 1) (by simpa using hh.symm)
          have hi' := hd l⁻¹ l
          rw [inv_mul_cancel, h1] at hi'
          rw [hd, ← hdl]
          exact hi'.symm
        · exact (MulAction.stabilizer G (f.1 x)).mul_mem
            ((MulAction.stabilizer G (f.1 x)).inv_mem (stabilizer_le_map G f x hl)) hk
      refine ⟨QuotientGroup.mk (τ * l), ?_, ?_⟩
      · constructor
        · change (τ * l) • x = a
          rw [mul_smul, show l • x = x from hl, hτ]
        · change (τ * l) • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk σ
          change (QuotientGroup.mk ((τ * l) * 1) : G ⧸ M) = QuotientGroup.mk σ
          apply QuotientGroup.eq.mpr
          simpa only [mul_one, mul_inv_rev, mul_assoc] using hdiff
      · intro w hw
        induction w using QuotientGroup.induction_on with
        | _ ρ =>
          apply QuotientGroup.eq.mpr
          refine ⟨?_, ?_⟩
          · change (ρ⁻¹ * (τ * l)) • x = x
            have hwx : ρ • x = a := hw.1
            rw [mul_smul, mul_smul, show l • x = x from hl, hτ,
              ← hwx, inv_smul_smul]
          · have hwm : (QuotientGroup.mk ρ : G ⧸ M) = QuotientGroup.mk σ := by
              have hp := hw.2
              change (QuotientGroup.mk (ρ * 1) : G ⧸ M) = QuotientGroup.mk σ at hp
              simpa only [mul_one] using hp
            have hlm : (QuotientGroup.mk (τ * l) : G ⧸ M) = QuotientGroup.mk σ := by
              apply QuotientGroup.eq.mpr
              simpa only [mul_inv_rev, mul_assoc] using hdiff
            exact QuotientGroup.eq.mp (hwm.trans hlm.symm)

/-- Under the strengthened all-Galois kernel condition, every
inertia-degree-one norm is surjective. -/
theorem inertiaOne_push_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hi : inertiaDeg G d f x = 1) :
    Function.Surjective (A.push f) := by
  let n := Nat.card {a : X.carrier // f.1 a = f.1 x}
  have hn : 0 < n := by
    letI : Nonempty {a : X.carrier // f.1 a = f.1 x} := ⟨⟨x, rfl⟩⟩
    exact Nat.card_pos
  let M := pointUnramifiedSubgroup G d hd (f.1 x) n
  have hMo : IsOpen (M : Set G) :=
    pointUnramifiedSubgroup_isOpen G d hd hd_cont hd_surj (f.1 x) n hn
  have hMJ : M ≤ MulAction.stabilizer G (f.1 x) :=
    pointUnramifiedSubgroup_le G d hd (f.1 x) n
  have hIM : inertiaSub G d hd (f.1 x) ≤ M :=
    pointUnramifiedSubgroup_contains_inertia G d hd (f.1 x) n
  have hMn : MulAction.stabilizer G (f.1 x) ≤ Subgroup.normalizer M :=
    pointUnramifiedSubgroup_normalized G d hd (f.1 x) n
  let E := MulAction.stabilizer G x ⊓ M
  have hEo : IsOpen (E : Set G) := (X.cont x).inter hMo
  let W := quotObj G E hEo
  let Z := quotObj G M hMo
  let h : W ⟶ X := quotientPointMor G E hEo x inf_le_left
  let g : Z ⟶ Y := quotientPointMor G M hMo (f.1 x) hMJ
  let f' : W ⟶ Z := quotientPointMor G E hEo (QuotientGroup.mk 1)
    (by
        change E ≤ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ M)
        rw [quotient_one_stabilizer M]
        exact inf_le_right)
  have hc : IsCartesianSq G X Y W Z h f' f g :=
    inertiaOne_mixed_cartesian d hd f hf x hi M hMo hMJ hIM
  have hg : IsGaloisMap G g := quotientPointMor_isGalois_of_normalizer G M hMo
    hf.2.1 (f.1 x) hMJ hMn
  have hcomp : f' ≫ g = quotientPointMor G E hEo (f.1 x)
      (inf_le_right.trans hMJ) := by
    apply Subtype.ext
    funext w
    induction w using QuotientGroup.induction_on with
    | _ σ =>
      change (σ * 1) • f.1 x = σ • f.1 x
      rw [mul_one]
  have hfg : IsGaloisMap G (f' ≫ g) := by
    rw [hcomp]
    exact quotientPointMor_isGalois_of_normalizer G E hEo hf.2.1 (f.1 x)
      (inf_le_right.trans hMJ)
      ((le_inf (stabilizer_le_normalizer_of_galois G f hf x) hMn).trans
        Subgroup.inf_normalizer_le_normalizer_inf)
  let z : Z.carrier := QuotientGroup.mk 1
  have hgz : g.1 z = f.1 x := by
    change (1 : G) • f.1 x = f.1 x
    exact one_smul _ _
  have hstab : MulAction.stabilizer G z = M := by
    change MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ M) = M
    exact quotient_one_stabilizer M
  have hu : Unramified G d hd g z := by
    change (inertiaSub G d hd z).relIndex (inertiaSub G d hd (g.1 z)) = 1
    have heq : inertiaSub G d hd z = inertiaSub G d hd (f.1 x) := by
      change dKernel G d hd ⊓ MulAction.stabilizer G z = _
      rw [hstab]
      apply le_antisymm
      · exact inf_le_inf_left _ hMJ
      · exact le_inf inf_le_left hIM
    rw [heq, hgz]
    exact Subgroup.relIndex_self _
  have hdeg : Nat.card ↥(deck G g) = n := by
    rw [IV_6_ex19.deck_card_eq_fiber g hg (f.1 x), ← hgz,
      fiber_card_eq_stabilizer_relIndex G g hg.1 z, hgz,
      hstab]
    exact pointUnramifiedSubgroup_index G d hd hd_surj (f.1 x) n hn
  obtain ⟨e, _, _, _⟩ :=
    (Neukirch_ANT_IV_6_Ex16.Sec6B.IV_6_ex16.statement G d hd hd_cont hd_surj
      Z Y hg.1 hg.2.1 g z hu).2
  letI : IsCyclic ↥(deck G g) := isCyclic_of_injective e.toMonoidHom e.injective
  obtain ⟨σ, hσ⟩ := finiteCyclicDeck_generator G g
  exact mixed_square_push_surjective d hd Zmod ιZ hZ A v hv h18 h19
    f f' g h hc hf (quotientConnected G E hEo) (quotientConnected G M hMo)
    hfg hg x hi z hu σ hσ hdeg

end NT0319V2



/- Inline development: NT0319V2R2UnramifiedReduction.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Saturating the source stabilizer by base inertia gives the actual
maximal unramified intermediate cover. -/
noncomputable def unramifiedIntermediateSubgroup
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) : Subgroup G :=
  MulAction.stabilizer G x ⊔ inertiaSub G d hd (f.1 x)

theorem unramifiedIntermediateSubgroup_le
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    unramifiedIntermediateSubgroup d hd f x ≤ MulAction.stabilizer G (f.1 x) :=
  sup_le (stabilizer_le_map G f x) inf_le_right

theorem unramifiedIntermediateSubgroup_degree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    unramifiedIntermediateSubgroup d hd f x ≤
      (dImg G d x).toSubgroup.comap (degreeHom G d hd) := by
  apply sup_le
  · intro σ hσ
    exact AddSubgroup.subset_closure ⟨σ, hσ, rfl⟩
  · intro σ hσ
    change d σ ∈ dImg G d x
    rw [show d σ = 0 from hσ.1]
    exact AddSubgroup.zero_mem _

theorem unramifiedIntermediateSubgroup_normalized
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (unramifiedIntermediateSubgroup d hd f x) := by
  have hI : MulAction.stabilizer G (f.1 x) ≤
      Subgroup.normalizer (inertiaSub G d hd (f.1 x)) := by
    have hker : (dKernel G d hd).Normal := by
      have heq : dKernel G d hd = (degreeHom G d hd).ker := by
        ext σ; rfl
      rw [heq]
      infer_instance
    apply le_trans (le_inf (by rw [Subgroup.normalizer_eq_top]; exact le_top)
      (MulAction.stabilizer G (f.1 x)).le_normalizer)
      Subgroup.inf_normalizer_le_normalizer_inf
  exact (le_inf (stabilizer_le_normalizer_of_galois G f hf x) hI).trans
    (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)

/-- Actual factorization with surjective ramified norm and unramified lower
cover. No reciprocity map or extra descent premise occurs here. -/
theorem norm_range_eq_unramifiedIntermediate
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    ∃ (T : BSet G) (g : T ⟶ Y) (t : T.carrier),
      IsGaloisMap G g ∧ Unramified G d hd g t ∧
      g.1 t = f.1 x ∧ dImg G d t = dImg G d x ∧
      (A.push f).range = (A.push g).range := by
  let K := unramifiedIntermediateSubgroup d hd f x
  have hK : MulAction.stabilizer G x ≤ K := le_sup_left
  have hKJ : K ≤ MulAction.stabilizer G (f.1 x) :=
    unramifiedIntermediateSubgroup_le d hd f x
  have hKo : IsOpen (K : Set G) := Subgroup.isOpen_mono hK (X.cont x)
  let T := quotObj G K hKo
  let q : X ⟶ T := intermediatePointMor G hf.1 x K hK hKo
  let g : T ⟶ Y := quotientPointMor G K hKo (f.1 x) hKJ
  let t : T.carrier := QuotientGroup.mk 1
  have hqt : q.1 x = t := intermediatePointMor_apply_base G hf.1 x K hK hKo
  have hgt : g.1 t = f.1 x := by
    change (1 : G) • f.1 x = f.1 x
    exact one_smul _ _
  have htstab : MulAction.stabilizer G t = K := by
    change MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ K) = K
    exact quotient_one_stabilizer K
  have hDt : dImg G d t = dImg G d x := by
    apply le_antisymm
    · change AddSubgroup.closure (d '' (MulAction.stabilizer G t : Set G)) ≤ dImg G d x
      apply (AddSubgroup.closure_le (K := dImg G d x)).2
      rintro _ ⟨σ, hσ, rfl⟩
      rw [htstab] at hσ
      exact unramifiedIntermediateSubgroup_degree d hd f x hσ
    · have hm : dImg G d x ≤ dImg G d (q.1 x) := by
        apply AddSubgroup.closure_mono
        exact Set.image_mono (stabilizer_le_map G q x)
      rwa [hqt] at hm
  have hqG : IsGaloisMap G q := intermediatePointMor_isGalois G f hf x K hK hKJ hKo
  have hqi : inertiaDeg G d q x = 1 := by
    change (dImg G d x).relIndex (dImg G d (q.1 x)) = 1
    rw [hqt, hDt]
    exact AddSubgroup.relIndex_self _
  have hqsurj := inertiaOne_push_surjective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
    q hqG x hqi
  have hgG : IsGaloisMap G g := quotientPointMor_isGalois_of_normalizer G K hKo
    hf.2.1 (f.1 x) hKJ (unramifiedIntermediateSubgroup_normalized d hd f hf x)
  have hgu : Unramified G d hd g t := by
    change (inertiaSub G d hd t).relIndex (inertiaSub G d hd (g.1 t)) = 1
    have heq : inertiaSub G d hd t = inertiaSub G d hd (f.1 x) := by
      change dKernel G d hd ⊓ MulAction.stabilizer G t = _
      rw [htstab]
      apply le_antisymm
      · exact inf_le_inf_left _ hKJ
      · exact le_inf inf_le_left le_sup_right
    rw [heq, hgt]
    exact Subgroup.relIndex_self _
  refine ⟨T, g, t, hgG, hgu, hgt, hDt, ?_⟩
  have hfactor : q ≫ g = f := intermediatePointMor_factor G f hf.1 x K hK hKJ hKo
  rw [← hfactor, A.push_comp]
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨A.push q a, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := hqsurj a
    exact ⟨c, rfl⟩

/-- All finite norm quotients have exactly the inertia degree under V2. -/
theorem norm_index_eq_inertiaDeg
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    (A.push f).range.index = inertiaDeg G d f x := by
  obtain ⟨T, g, t, hg, hu, hgt, hDt, hnorm⟩ :=
    norm_range_eq_unramifiedIntermediate d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 f hf x
  obtain ⟨e, _, _, _⟩ :=
    (Neukirch_ANT_IV_6_Ex16.Sec6B.IV_6_ex16.statement G d hd hd_cont hd_surj
      T Y hg.1 hg.2.1 g t hu).2
  letI : IsCyclic ↥(deck G g) := isCyclic_of_injective e.toMonoidHom e.injective
  obtain ⟨σ, hσ⟩ := finiteCyclicDeck_generator G g
  rw [hnorm, (h19 T Y g hg).1, IV_6_ex19.card_abelianization_deck_eq g σ hσ,
    Nat.card_congr e.toEquiv]
  change Nat.card (ZMod (inertiaDeg G d g t)) = _
  rw [Nat.card_zmod]
  change (dImg G d t).relIndex (dImg G d (g.1 t)) =
    (dImg G d x).relIndex (dImg G d (f.1 x))
  rw [hDt, hgt]

/-- In particular the degree character accounts for every finite deck
abelianization; no ramified abelian quotient survives the V2 kernel clause. -/
theorem card_deck_abelianization_eq_inertiaDeg
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier) :
    Nat.card (Abelianization ↥(deck G f)) = inertiaDeg G d f x := by
  rw [← (h19 X Y f hf).1]
  exact norm_index_eq_inertiaDeg d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 f hf x

/-- Every norm subgroup is determined by its valuation image. -/
theorem mem_norm_iff_valuation_multiple
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    (V : AddSubgroup ZHatModel)
    (hV : ∀ (T : BSet G) (hT : IsConn G T),
      AddSubgroup.map (ιZ T hT).toAddMonoidHom (v.app T).range = V)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (b : A.obj Y) :
    b ∈ (A.push f).range ↔
      ∃ w ∈ V, ιZ Y hf.2.1 (v.app Y b) = inertiaDeg G d f x • w := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨ιZ X hf.1 (v.app X a), ?_, ?_⟩
    · rw [← hV X hf.1]
      exact ⟨v.app X a, ⟨a, rfl⟩, rfl⟩
    · have hn := DFunLike.congr_fun (v.natural_push f) a
      change v.app Y (A.push f a) = Zmod.push f (v.app X a) at hn
      rw [hn]
      exact (hZ X Y hf.1 hf.2.1 f x).2 _
  · rintro ⟨w, hw, hb⟩
    obtain ⟨T, g, t, hg, hu, hgt, hDt, hnorm⟩ :=
      norm_range_eq_unramifiedIntermediate d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 f hf x
    rw [← hV T hg.1] at hw
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hw
    have ha' : ιZ T hg.1 (v.app T a) = w := ha
    have hval : v.app Y (b - A.push g a) = 0 := by
      apply (ιZ Y hf.2.1).injective
      have hn := DFunLike.congr_fun (v.natural_push g) a
      change v.app Y (A.push g a) = Zmod.push g (v.app T a) at hn
      have hi : inertiaDeg G d g t = inertiaDeg G d f x := by
        change (dImg G d t).relIndex (dImg G d (g.1 t)) = _
        rw [hgt, hDt]
        rfl
      rw [map_sub, map_sub, hn, (hZ T Y hg.1 hf.2.1 g t).2,
        ha', hi, hb, sub_self, map_zero]
    obtain ⟨e, _, _, _⟩ :=
      (Neukirch_ANT_IV_6_Ex16.Sec6B.IV_6_ex16.statement G d hd hd_cont hd_surj
        T Y hg.1 hg.2.1 g t hu).2
    letI : IsCyclic ↥(deck G g) := isCyclic_of_injective e.toMonoidHom e.injective
    obtain ⟨σ, hσ⟩ := finiteCyclicDeck_generator G g
    obtain ⟨c, _, hc⟩ := (h18.1 T Y hg.1 hg.2.1 g t hu σ hσ).2.2.2 _ hval
    rw [hnorm]
    refine ⟨a + c, ?_⟩
    rw [map_add, hc]
    abel

end NT0319V2



/- Inline development: NT0319V2R2AbelianUnramified.lean. -/

/- Copied with attribution from NT0314ActualIndexAssembly.lean. -/

namespace NT0314ExactSequenceIndex

variable {G B : Type*} [Group G] [Group B]

noncomputable def normalSupCosetEquiv (H N : Subgroup G) [N.Normal] :
    (↥N ⧸ H.subgroupOf N) ≃ (↥(H ⊔ N) ⧸ H.subgroupOf (H ⊔ N)) := by
  let i : ↥N → ↥(H ⊔ N) := fun n => ⟨n.val, (le_sup_right : N ≤ H ⊔ N) n.property⟩
  let f : (↥N ⧸ H.subgroupOf N) → (↥(H ⊔ N) ⧸ H.subgroupOf (H ⊔ N)) :=
    Quotient.map i (by
      intro a b hab
      simpa only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.coe_mul, Subgroup.coe_inv, i] using hab)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn' with | _ a =>
      induction b using Quotient.inductionOn' with | _ b =>
        apply Quotient.sound'
        simpa only [f, Quotient.map_mk, QuotientGroup.leftRel_apply,
          Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, i] using
          (Quotient.exact' hab)
  · intro q
    induction q using Quotient.inductionOn' with | _ q =>
      obtain ⟨n, hn, h, hh, hnh⟩ :=
        (Subgroup.mem_sup_of_normal_left (s := N) (t := H)).mp
          (by rw [sup_comm]; exact q.property)
      refine ⟨QuotientGroup.mk (⟨n, hn⟩ : ↥N), ?_⟩
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change n⁻¹ * q.val ∈ H
      rw [← hnh]
      simpa using hh

/-- Finite or infinite indices in a group exact sequence factor without
requiring H normal or the ambient group finite. -/
theorem index_eq_kernel_index_mul_image_index (H : Subgroup G) (f : G →* B) :
    H.index = (H.subgroupOf f.ker).index * (H.map f).relIndex f.range := by
  have hcoset : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker :=
    Nat.card_congr (normalSupCosetEquiv H f.ker).symm
  calc
    H.index = H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index :=
      (Subgroup.relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)).symm
    _ = H.relIndex f.ker * (H ⊔ f.ker).index := by rw [hcoset]
    _ = (H.subgroupOf f.ker).index * (H.map f).relIndex f.range := by
      rw [← Subgroup.comap_map_eq, Subgroup.index_comap]
      rfl

end NT0314ExactSequenceIndex

namespace NT0314ActualIndexAssembly

variable {G B : Type*} [Group G] [Group B]

theorem relIndex_eq_kernel_relIndex_mul_image_relIndex
    (H K : Subgroup G) (hHK : H ≤ K) (hK0 : K.index ≠ 0) (f : G →* B) :
    H.relIndex K = (H ⊓ f.ker).relIndex (K ⊓ f.ker) *
      (H.map f).relIndex (K.map f) := by
  let I := f.ker
  let R := f.range
  have hH := NT0314ExactSequenceIndex.index_eq_kernel_index_mul_image_index H f
  have hK := NT0314ExactSequenceIndex.index_eq_kernel_index_mul_image_index K f
  have hHI : (H.subgroupOf I).index = (H ⊓ I).relIndex I :=
    (Subgroup.inf_relIndex_right H I).symm
  have hKI : (K.subgroupOf I).index = (K ⊓ I).relIndex I :=
    (Subgroup.inf_relIndex_right K I).symm
  rw [hHI] at hH
  rw [hKI] at hK
  have hIK : H ⊓ I ≤ K ⊓ I := inf_le_inf_right I hHK
  have hIR : K.map f ≤ R := Subgroup.map_le_range f K
  have hImage : H.map f ≤ K.map f := Subgroup.map_mono hHK
  have hI := Subgroup.relIndex_mul_relIndex (H ⊓ I) (K ⊓ I) I hIK inf_le_right
  have hR := Subgroup.relIndex_mul_relIndex (H.map f) (K.map f) R hImage hIR
  have hHKindex := Subgroup.relIndex_mul_index hHK
  have hprod : ((H ⊓ I).relIndex (K ⊓ I) * (H.map f).relIndex (K.map f)) * K.index =
      H.relIndex K * K.index := by
    rw [hHKindex, hH, hK]
    simp only [R, I] at hI hR ⊢
    calc
      _ = ((H ⊓ f.ker).relIndex (K ⊓ f.ker) * (K ⊓ f.ker).relIndex f.ker) *
          ((H.map f).relIndex (K.map f) * (K.map f).relIndex f.range) := by ac_rfl
      _ = _ := by rw [hI, hR]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hK0) hprod.symm

end NT0314ActualIndexAssembly

namespace NT0314ActualIndexAssembly
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private def dHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := by
    apply Multiplicative.ext
    have h := hd 1 1
    simp only [one_mul] at h
    change d (1 : G) = 0
    linear_combination -h
  map_mul' := hd

private theorem dImg_eq_map
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h1 := hd 1 1
      simp only [one_mul] at h1
      change d (1 : G) = 0
      linear_combination -h1
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

theorem stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) =
      ramIdx G d hd f x * inertiaDeg G d f x := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let F := dHom G d hd
  have hHK : H ≤ K := LeanNTBench.ClassField.Sec6B.IV_6_ex20.stabilizer_le_map G f x
  have hK0 : K.index ≠ 0 := by
    letI : Finite (G ⧸ K) :=
      Subgroup.quotient_finite_of_isOpen K (Y.cont (f.1 x))
    exact K.index_ne_zero_of_finite
  have h := relIndex_eq_kernel_relIndex_mul_image_relIndex H K hHK hK0 F
  have hker : F.ker = dKernel G d hd := by
    ext σ
    change Multiplicative.ofAdd (d σ) = 1 ↔ d σ = 0
    simp
  have himageX : H.map F = (dImg G d x).toSubgroup := by
    ext z
    have he := dImg_eq_map G d hd x
    change z ∈ H.map F ↔ z.toAdd ∈ dImg G d x
    change z ∈ H.map F ↔ z.toAdd ∈ (dImg G d x : Set ZHatModel)
    rw [he]
    constructor
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, congrArg Multiplicative.toAdd heq⟩
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, Multiplicative.ext heq⟩
  have himageY : K.map F = (dImg G d (f.1 x)).toSubgroup := by
    ext z
    have he := dImg_eq_map G d hd (f.1 x)
    change z ∈ K.map F ↔ z.toAdd ∈ dImg G d (f.1 x)
    change z ∈ K.map F ↔ z.toAdd ∈ (dImg G d (f.1 x) : Set ZHatModel)
    rw [he]
    constructor
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, congrArg Multiplicative.toAdd heq⟩
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, Multiplicative.ext heq⟩
  rw [hker, himageX, himageY] at h
  change H.relIndex K = (H ⊓ dKernel G d hd).relIndex (K ⊓ dKernel G d hd) *
    (dImg G d x).relIndex (dImg G d (f.1 x)) at h
  simpa only [H, K, ramIdx, inertiaDeg, inertiaSub, inf_comm] using h

end NT0314ActualIndexAssembly


namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem card_abelianization_of_comm {B : Type*} [Group B]
    (hc : ∀ a b : B, a * b = b * a) : Nat.card (Abelianization B) = Nat.card B := by
  have hcenter : Subgroup.center B = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [Subgroup.mem_center_iff]
    exact fun g => hc g x
  have hcom : commutator B = ⊥ := (commutator_eq_bot_iff_center_eq_top (G := B)).mpr hcenter
  change Nat.card (B ⧸ commutator B) = Nat.card B
  rw [← Subgroup.index_eq_card, hcom, Subgroup.index_bot]

/-- The V2 all-Galois kernel assumption actually forces every finite
abelian Galois cover to be unramified. -/
theorem abelian_galois_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (hc : ∀ a b : ↥(deck G f), a * b = b * a) :
    Unramified G d hd f x := by
  have hn := card_deck_abelianization_eq_inertiaDeg d hd hd_cont hd_surj
    Zmod ιZ hZ A v hv h18 h19 f hf x
  rw [card_abelianization_of_comm hc, IV_6_ex19.deck_card_eq_fiber f hf (f.1 x),
    fiber_card_eq_stabilizer_relIndex G f hf.1 x,
    NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d hd f x] at hn
  have hpos : 0 < inertiaDeg G d f x := by
    rw [← card_deck_abelianization_eq_inertiaDeg d hd hd_cont hd_surj Zmod ιZ hZ
      A v hv h18 h19 f hf x]
    exact Nat.card_pos
  change ramIdx G d hd f x = 1
  apply Nat.mul_right_cancel hpos
  simpa using hn

end NT0319V2


/- Inline development: NT0319V2R2PointDegree.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem deck_comm_of_stabilizer_commutator_le
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f) (x : X.carrier)
    (hc : commutator ↥(MulAction.stabilizer G (f.1 x)) ≤
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) :
    ∀ a b : ↥(deck G f), a * b = b * a := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (stabilizer_le_normalizer_of_galois G f hf x)
  let e := pointedDeckEquiv G f hf x
  have hcomm := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  intro a b
  apply e.symm.injective
  rw [map_mul, map_mul]
  exact hcomm.comm _ _

set_option maxHeartbeats 1000000 in
/-- Every open abelian quotient of a point stabilizer kills degree-zero
inertia under the exact V2 hypotheses. -/
theorem point_inertia_mem_open_abelian
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {Y : BSet G} (hY : IsConn G Y) (y : Y.carrier)
    (N : Subgroup ↥(MulAction.stabilizer G y)) (hNo : IsOpen (N : Set ↥(MulAction.stabilizer G y)))
    (hNc : commutator ↥(MulAction.stabilizer G y) ≤ N)
    (σ : ↥(MulAction.stabilizer G y)) (hσ : d σ.val = 0) : σ ∈ N := by
  let J := MulAction.stabilizer G y
  let H := N.map J.subtype
  have hHJ : H ≤ J := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hsub : H.subgroupOf J = N := by
    change (N.map J.subtype).comap J.subtype = N
    exact Subgroup.comap_map_eq_self_of_injective J.subtype_injective N
  letI : N.Normal := Subgroup.Normal.of_commutator_le _ hNc
  have hHn : (H.subgroupOf J).Normal := by rw [hsub]; infer_instance
  have hHo : IsOpen (H : Set G) := by
    change IsOpen (Subtype.val '' (N : Set J))
    exact (Y.cont y).isOpenMap_subtype_val _ hNo
  let X := quotObj G H hHo
  let x : X.carrier := QuotientGroup.mk 1
  let f : X ⟶ Y := quotientPointMor G H hHo y hHJ
  have hfx : f.1 x = y := by
    change (1 : G) • y = y
    exact one_smul _ _
  have hx : MulAction.stabilizer G x = H := by
    change MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ H) = H
    exact quotient_one_stabilizer H
  have hf : IsGaloisMap G f := quotientPointMor_isGalois_of_normalizer G H hHo hY y hHJ
    (Subgroup.le_normalizer_of_normal_subgroupOf hHJ)
  have hc : commutator ↥(MulAction.stabilizer G (f.1 x)) ≤
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) := by
    rw [hfx, hx]
    change commutator J ≤ H.subgroupOf J
    rw [hsub]
    exact hNc
  have hu := abelian_galois_unramified d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 f hf x
    (deck_comm_of_stabilizer_commutator_le f hf x hc)
  have hinertia : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x :=
    Subgroup.relIndex_eq_one.mp hu
  have hσI : σ.val ∈ inertiaSub G d hd (f.1 x) := by
    rw [hfx]
    exact ⟨hσ, σ.property⟩
  have hσH : σ.val ∈ H := by
    rw [← hx]
    exact (hinertia hσI).2
  have hσsub : σ ∈ H.subgroupOf J := hσH
  rwa [hsub] at hσsub

/-- Degree-zero elements are in the closed commutator of every open point
stabilizer. This is the substantive topological injectivity step. -/
theorem point_degreeKernel_le_closedCommutator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {Y : BSet G} (hY : IsConn G Y) (y : Y.carrier) :
    ((degreeHom G d hd).comp (MulAction.stabilizer G y).subtype).ker ≤
      (commutator ↥(MulAction.stabilizer G y)).topologicalClosure := by
  let J := MulAction.stabilizer G y
  letI : CompactSpace J := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen J (Y.cont y)).isCompact
  let D : ClosedSubgroup J :=
    ⟨(commutator J).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  intro σ hσ
  change σ ∈ D.toSubgroup
  have hD := ProfiniteGrp.closedSubgroup_eq_sInf_open D
  rw [hD]
  apply Subgroup.mem_sInf.mpr
  intro N hN
  exact point_inertia_mem_open_abelian d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
    hY y N hN.1 ((Subgroup.le_topologicalClosure _).trans hN.2) σ hσ

end NT0319V2


/- Inline development: NT0319V2R2PointDegreeEquiv.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def normalizedPointDegree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier) :
    ↥(MulAction.stabilizer G y) →* Multiplicative ZHat :=
  ((divideB (dImg G d y) (point_dImg_index_ne_zero G d hd hd_surj y)).comp
    (pointDegreeHom G d hd y)).toMultiplicative

theorem normalizedPointDegree_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier)
    (σ : ↥(MulAction.stabilizer G y)) :
    (dImg G d y).index • (normalizedPointDegree d hd hd_surj y σ).toAdd =
      modelZHatEquiv (d σ.val) :=
  divideB_spec (dImg G d y) (point_dImg_index_ne_zero G d hd hd_surj y)
    (pointDegreeHom G d hd y (Additive.ofMul σ))

theorem normalizedPointDegree_continuous
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) : Continuous (normalizedPointDegree d hd hd_surj y) := by
  have hE : Continuous (modelZHatEquiv : ZHatModel → ZHat) := by
    change Continuous (fun z : ZHatModel => zpZHatEquiv (modelZPEquiv z))
    exact zpZHatEquiv.continuous.comp (continuous_pi fun p => continuous_apply p.1)
  change Continuous fun σ : ↥(MulAction.stabilizer G y) =>
    NT0315Profinite.zHatDivide (dImg G d y).index
      (Nat.pos_of_ne_zero (point_dImg_index_ne_zero G d hd hd_surj y))
      ⟨modelZHatEquiv (d σ.val), _⟩
  apply (map_continuous (NT0315Profinite.zHatDivide _ _)).comp
  exact (hE.comp (hd_cont.comp continuous_subtype_val)).subtype_mk _

theorem normalizedPointDegree_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier) :
    Function.Surjective (normalizedPointDegree d hd hd_surj y) := by
  intro z
  obtain ⟨b, hb⟩ := divideB_surjective (dImg G d y)
    (point_dImg_index_ne_zero G d hd hd_surj y) z.toAdd
  obtain ⟨σ, hσ⟩ := pointDegreeHom_surjective G d hd y b
  refine ⟨σ.toMul, ?_⟩
  change divideB _ (point_dImg_index_ne_zero G d hd hd_surj y)
    (pointDegreeHom G d hd y σ) = z.toAdd
  rw [hσ, hb]

theorem normalizedPointDegree_ker
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d) {Y : BSet G} (y : Y.carrier) :
    (normalizedPointDegree d hd hd_surj y).ker =
      ((degreeHom G d hd).comp (MulAction.stabilizer G y).subtype).ker := by
  ext σ
  change (normalizedPointDegree d hd hd_surj y σ).toAdd = 0 ↔ d σ.val = 0
  have hs := normalizedPointDegree_spec d hd hd_surj y σ
  constructor
  · intro h
    rw [h, nsmul_zero] at hs
    exact modelZHatEquiv.injective (hs.symm.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero] at hs
    apply NT0315Profinite.zHatMulNat_injective
      (Nat.pos_of_ne_zero (point_dImg_index_ne_zero G d hd hd_surj y))
    change (dImg G d y).index • _ = (dImg G d y).index • (0 : ZHat)
    rw [hs, nsmul_zero]

private theorem normalizedPointDegree_commutator_le_ker
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) :
    (commutator ↥(MulAction.stabilizer G y)).topologicalClosure ≤
      (normalizedPointDegree d hd hd_surj y).ker := by
  apply Subgroup.topologicalClosure_minimal _
    (Abelianization.commutator_subset_ker (normalizedPointDegree d hd hd_surj y))
  exact isClosed_singleton.preimage (normalizedPointDegree_continuous d hd hd_cont hd_surj y)

noncomputable def pointTopDegree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) :
    TopologicalAbelianization ↥(MulAction.stabilizer G y) →* Multiplicative ZHat :=
  QuotientGroup.lift _ (normalizedPointDegree d hd hd_surj y)
    (normalizedPointDegree_commutator_le_ker d hd hd_cont hd_surj y)

@[simp] theorem pointTopDegree_mk
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) (σ : ↥(MulAction.stabilizer G y)) :
    pointTopDegree d hd hd_cont hd_surj y (QuotientGroup.mk σ) =
      normalizedPointDegree d hd hd_surj y σ := rfl

theorem pointTopDegree_continuous
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) : Continuous (pointTopDegree d hd hd_cont hd_surj y) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact normalizedPointDegree_continuous d hd hd_cont hd_surj y

theorem pointTopDegree_bijective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {Y : BSet G} (hY : IsConn G Y) (y : Y.carrier) :
    Function.Bijective (pointTopDegree d hd hd_cont hd_surj y) := by
  constructor
  · apply (pointTopDegree d hd hd_cont hd_surj y).ker_eq_bot_iff.mp
    apply le_antisymm
    · intro q hq
      induction q using QuotientGroup.induction_on with
      | _ σ =>
        apply (QuotientGroup.eq_one_iff _).mpr
        apply point_degreeKernel_le_closedCommutator d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hY y
        rw [← normalizedPointDegree_ker d hd hd_surj y]
        exact hq
    · exact bot_le
  · intro z
    obtain ⟨σ, hσ⟩ := normalizedPointDegree_surjective d hd hd_surj y z
    exact ⟨QuotientGroup.mk σ, hσ⟩

end NT0319V2


/- Inline development: NT0319V2R2ValuationResidue.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def modelResidue (n : ℕ) (hn : 0 < n) : ZHatModel →+ ZMod n :=
  (zHatReduction n hn).toAddMonoidHom.comp modelZHatEquiv.toAddMonoidHom

@[simp] theorem modelResidue_int (n : ℕ) (hn : 0 < n) (m : ℤ) :
    modelResidue n hn (m : ZHatModel) = (m : ZMod n) := by
  change zHatReduction n hn (modelZHatEquiv (m : ZHatModel)) = (m : ZMod n)
  rw [modelZHatEquiv_intCast]
  exact NT0315Profinite.zHatReduction_int n hn m

@[simp] theorem modelResidue_nsmul (n : ℕ) (hn : 0 < n) (z : ZHatModel) :
    modelResidue n hn (n • z) = 0 := by
  rw [map_nsmul]
  simp [nsmul_eq_mul]

/-- The henselian image is saturated for residue congruences, even though
its elements need not be integers. -/
theorem henselian_residue_zero_iff
    (V : AddSubgroup ZHatModel)
    (hInt : ∀ m : ℤ, (m : ZHatModel) ∈ V)
    (hDecomp : ∀ n : ℕ, 0 < n → ∀ z ∈ V,
      ∃ (m : ℤ) (w : ZHatModel), w ∈ V ∧ z = (m : ZHatModel) + n • w)
    (n : ℕ) (hn : 0 < n) (z : ZHatModel) (hz : z ∈ V) :
    modelResidue n hn z = 0 ↔ ∃ w ∈ V, z = n • w := by
  constructor
  · intro h
    obtain ⟨m, w, hw, he⟩ := hDecomp n hn z hz
    have hm : (m : ZMod n) = 0 := by
      rw [he, map_add, modelResidue_int, modelResidue_nsmul, add_zero] at h
      exact h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp hm
    refine ⟨(k : ZHatModel) + w, V.add_mem (hInt k) hw, ?_⟩
    rw [he, hk, nsmul_add, nsmul_eq_mul]
    push_cast
    simp only [nsmul_eq_mul]
  · rintro ⟨w, _, rfl⟩
    exact modelResidue_nsmul n hn w

noncomputable def valuationResidue
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (Y : BSet G) (hY : IsConn G Y) (n : ℕ) (hn : 0 < n) :
    A.obj Y →+ ZMod n :=
  (modelResidue n hn).comp ((ιZ Y hY).toAddMonoidHom.comp (v.app Y))

 theorem valuationResidue_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (Y : BSet G) (hY : IsConn G Y) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (valuationResidue d hd Zmod ιZ A v Y hY n hn) := by
  obtain ⟨V, hInt, _, _, hV⟩ := hv
  intro z
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective z
  have hmem := hInt m
  rw [← hV Y hY] at hmem
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hmem
  refine ⟨a, ?_⟩
  change modelResidue n hn (ιZ Y hY (v.app Y a)) = z
  have ha' : ιZ Y hY (v.app Y a) = (m : ZHatModel) := ha
  rw [ha', modelResidue_int, hm]

 theorem valuationResidue_ker
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (n : ℕ) (hn : 0 < n) (hindex : (A.push f).range.index = n) :
    (valuationResidue d hd Zmod ιZ A v Y hf.2.1 n hn).ker = (A.push f).range := by
  obtain ⟨V, hInt, hDecomp, hDiv, hV⟩ := hv
  obtain ⟨x⟩ := hf.1.1
  have hi : inertiaDeg G d f x = n :=
    (norm_index_eq_inertiaDeg d hd hd_cont hd_surj Zmod ιZ hZ A v
      ⟨V, hInt, hDecomp, hDiv, hV⟩ h18 h19 f hf x).symm.trans hindex
  ext b
  change modelResidue n hn (ιZ Y hf.2.1 (v.app Y b)) = 0 ↔ _
  have hb : ιZ Y hf.2.1 (v.app Y b) ∈ V := by
    rw [← hV Y hf.2.1]
    exact ⟨v.app Y b, ⟨b, rfl⟩, rfl⟩
  rw [henselian_residue_zero_iff V hInt hDecomp n hn _ hb,
    mem_norm_iff_valuation_multiple d hd hd_cont hd_surj Zmod ιZ hZ A v
      ⟨V, hInt, hDecomp, hDiv, hV⟩ h18 h19 V hV f hf x b, hi]

end NT0319V2


/- Inline development: NT0319V2R2PointDegreeNaturality.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def pointDegreeAdd
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {Y : BSet G} (y : Y.carrier) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G y)) →+ ZHat :=
  (pointTopDegree d hd hd_cont hd_surj y).toAdditive

 theorem pointDegreeAdd_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointDegreeAdd d hd hd_cont hd_surj (f.1 x) (pointAbelianizationPush G f x a) =
      inertiaDeg G d f x • pointDegreeAdd d hd hd_cont hd_surj x a := by
  induction a using Quotient.inductionOn with
  | h σ =>
    change (normalizedPointDegree d hd hd_surj (f.1 x)
      ⟨σ.val, stabilizer_le_map G f x σ.property⟩).toAdd =
      inertiaDeg G d f x • (normalizedPointDegree d hd hd_surj x σ).toAdd
    apply NT0315Profinite.zHatMulNat_injective
      (Nat.pos_of_ne_zero (point_dImg_index_ne_zero G d hd hd_surj (f.1 x)))
    change (dImg G d (f.1 x)).index • (_ : ZHat) = (dImg G d (f.1 x)).index • (_ : ZHat)
    rw [normalizedPointDegree_spec]
    have hle : dImg G d x ≤ dImg G d (f.1 x) := by
      apply AddSubgroup.closure_mono
      exact Set.image_mono (stabilizer_le_map G f x)
    have hi := AddSubgroup.relIndex_mul_index hle
    change inertiaDeg G d f x * (dImg G d (f.1 x)).index = (dImg G d x).index at hi
    rw [← mul_nsmul, hi]
    exact (normalizedPointDegree_spec d hd hd_surj x σ).symm

/-- Transfer of the restriction of a character is the index power. -/
theorem transfer_restriction_character
    {K C : Type*} [Group K] [CommGroup C] (H : Subgroup K) [H.FiniteIndex]
    (ψ : K →* C) (a : K) : MonoidHom.transfer (ψ.comp H.subtype) a = ψ a ^ H.index := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  let r : K ⧸ H → K := fun q => T.2.leftQuotientEquiv q
  rw [transfer_eq_prod_representatives H (ψ.comp H.subtype) r
    (fun q => T.2.leftQuotientEquiv.symm_apply_apply q) a]
  change (∏ q : K ⧸ H, ψ ((r q)⁻¹ * a * r (a⁻¹ • q))) = _
  simp only [map_mul, map_inv, Finset.prod_mul_distrib]
  have hreindex : (∏ q : K ⧸ H, ψ (r (a⁻¹ • q))) = ∏ q : K ⧸ H, ψ (r q) := by
    exact Equiv.prod_comp (MulAction.toPerm a⁻¹ : (K ⧸ H) ≃ (K ⧸ H)) (fun q => ψ (r q))
  rw [hreindex, Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel, inv_mul_cancel, mul_one, one_mul]

 theorem d_conjugate
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (σ τ : G) : d (σ * τ * σ⁻¹) = d τ := by
  have he : degreeHom G d hd (σ * τ * σ⁻¹) = degreeHom G d hd τ := by
    simp only [map_mul, map_inv]
    rw [mul_comm (degreeHom G d hd σ), mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Multiplicative.toAdd he

 theorem dImg_smul
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (σ : G) : dImg G d (σ • x) = dImg G d x := by
  apply SetLike.ext
  intro z
  change z ∈ (dImg G d (σ • x) : Set ZHatModel) ↔ z ∈ (dImg G d x : Set ZHatModel)
  rw [point_dImg_eq_image G d hd, point_dImg_eq_image G d hd]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨σ⁻¹ * τ * σ, ?_, ?_⟩
    · change (σ⁻¹ * τ * σ) • x = x
      rw [mul_smul, mul_smul]
      have hτ' : τ • (σ • x) = σ • x := hτ
      rw [hτ', inv_smul_smul]
    · simpa only [inv_inv] using d_conjugate d hd σ⁻¹ τ
  · rintro ⟨τ, hτ, rfl⟩
    let b := stabilizerConj G x σ ⟨τ, hτ⟩
    refine ⟨b.val, b.property, ?_⟩
    exact d_conjugate d hd σ τ

 theorem pointDegreeAdd_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) (σ : G)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointDegreeAdd d hd hd_cont hd_surj (σ • x)
      ((orbitTopAbelianizationConj G x σ).toAdditive a) =
        pointDegreeAdd d hd hd_cont hd_surj x a := by
  induction a using Quotient.inductionOn with
  | h τ =>
    change (normalizedPointDegree d hd hd_surj (σ • x) (stabilizerConj G x σ τ)).toAdd =
      (normalizedPointDegree d hd hd_surj x τ).toAdd
    apply NT0315Profinite.zHatMulNat_injective
      (Nat.pos_of_ne_zero (point_dImg_index_ne_zero G d hd hd_surj x))
    change (dImg G d x).index • (_ : ZHat) = (dImg G d x).index • (_ : ZHat)
    have hs1 := normalizedPointDegree_spec d hd hd_surj (σ • x) (stabilizerConj G x σ τ)
    have hs0 := normalizedPointDegree_spec d hd hd_surj x τ
    rw [dImg_smul d hd x σ] at hs1
    rw [hs1, hs0]
    exact congrArg modelZHatEquiv (d_conjugate d hd σ τ.val)

 theorem pointDegreeAdd_push_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x)))) :
    pointDegreeAdd d hd hd_cont hd_surj (f.1 x)
      (pointAbelianizationPush G f x (pointAbelianizationPull G f x a)) =
        (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) •
          pointDegreeAdd d hd hd_cont hd_surj (f.1 x) a := by
  induction a using Quotient.inductionOn with
  | h σ =>
    let U := MulAction.stabilizer G (f.1 x)
    let V := MulAction.stabilizer G x
    let hVU : V ≤ U := stabilizer_le_map G f x
    let H := V.subgroupOf U
    letI : H.FiniteIndex := subgroupOf_finiteIndex G U V (Y.cont (f.1 x)) (X.cont x)
    let φ : H →* TopologicalAbelianization V :=
      (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
        (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
    let ψ : TopologicalAbelianization V →* Multiplicative ZHat :=
      (pointTopDegree d hd hd_cont hd_surj (f.1 x)).comp
        (orbitTopAbelianizationPush G U V hVU)
    have heq : ψ.comp φ = (normalizedPointDegree d hd hd_surj (f.1 x)).comp H.subtype := by
      ext t
      rfl
    have hc := DFunLike.congr_fun (transfer_map H φ ψ) σ
    rw [heq, transfer_restriction_character] at hc
    exact congrArg Multiplicative.toAdd hc

 theorem pointDegreeAdd_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x)))) :
    pointDegreeAdd d hd hd_cont hd_surj x (pointAbelianizationPull G f x a) =
      ramIdx G d hd f x • pointDegreeAdd d hd hd_cont hd_surj (f.1 x) a := by
  have hle : dImg G d x ≤ dImg G d (f.1 x) := by
    apply AddSubgroup.closure_mono
    exact Set.image_mono (stabilizer_le_map G f x)
  have hidx := AddSubgroup.relIndex_mul_index hle
  have hpos : 0 < inertiaDeg G d f x := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hbad : (dImg G d x).index = 0 := by
      change inertiaDeg G d f x * (dImg G d (f.1 x)).index = (dImg G d x).index at hidx
      rw [hzero, zero_mul] at hidx
      exact hidx.symm
    exact point_dImg_index_ne_zero G d hd hd_surj x hbad
  have hs := pointDegreeAdd_push_pull d hd hd_cont hd_surj f x a
  rw [pointDegreeAdd_push] at hs
  apply NT0315Profinite.zHatMulNat_injective hpos
  change inertiaDeg G d f x • (_ : ZHat) = inertiaDeg G d f x • (_ : ZHat)
  rw [hs, NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d hd f x,
    mul_nsmul]

end NT0319V2



/- Inline development: NT0319V2R2ConnectedDegree.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)

noncomputable def connectedDegreeAt (X : BSet G) (hX : IsConn G X) (x : X.carrier) :
    (piAbModulation G).obj X →+ ZHat :=
  (pointDegreeAdd d hd hd_cont hd_surj x).comp
    (connectedPointEvaluation G X hX x).toAddMonoidHom

 theorem connectedDegreeAt_eq (X : BSet G) (hX : IsConn G X) (x y : X.carrier) :
    connectedDegreeAt d hd hd_cont hd_surj X hX x =
      connectedDegreeAt d hd hd_cont hd_surj X hX y := by
  obtain ⟨σ, rfl⟩ := hX.2 x y
  apply AddMonoidHom.ext
  intro a
  change pointDegreeAdd d hd hd_cont hd_surj x _ =
    pointDegreeAdd d hd hd_cont hd_surj (σ • x)
      (connectedPointEvaluation G X hX (σ • x) a)
  rw [connectedPointEvaluation_conj, pointDegreeAdd_conj]
  rfl

noncomputable def connectedDegree (X : BSet G) (hX : IsConn G X) :
    (piAbModulation G).obj X →+ ZHat :=
  connectedDegreeAt d hd hd_cont hd_surj X hX (Classical.choice hX.1)

 theorem connectedDegree_eq_at (X : BSet G) (hX : IsConn G X) (x : X.carrier) :
    connectedDegree d hd hd_cont hd_surj X hX =
      connectedDegreeAt d hd hd_cont hd_surj X hX x :=
  connectedDegreeAt_eq d hd hd_cont hd_surj X hX _ x

 theorem connectedDegree_push {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : (piAbModulation G).obj X) :
    connectedDegree d hd hd_cont hd_surj Y hY ((piAbModulation G).push f a) =
      inertiaDeg G d f x • connectedDegree d hd hd_cont hd_surj X hX a := by
  rw [connectedDegree_eq_at d hd hd_cont hd_surj Y hY (f.1 x),
    connectedDegree_eq_at d hd hd_cont hd_surj X hX x]
  change pointDegreeAdd d hd hd_cont hd_surj (f.1 x)
    (connectedPointEvaluation G Y hY (f.1 x) (orbitAbelianizationPush G f a)) = _
  rw [connectedPointEvaluation_push, pointDegreeAdd_push]
  rfl

 theorem connectedDegree_pull {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : (piAbModulation G).obj Y) :
    connectedDegree d hd hd_cont hd_surj X hX ((piAbModulation G).pull f a) =
      ramIdx G d hd f x • connectedDegree d hd hd_cont hd_surj Y hY a := by
  rw [connectedDegree_eq_at d hd hd_cont hd_surj Y hY (f.1 x),
    connectedDegree_eq_at d hd hd_cont hd_surj X hX x]
  change pointDegreeAdd d hd hd_cont hd_surj x
    (connectedPointEvaluation G X hX x (orbitAbelianizationPull G f a)) = _
  rw [connectedPointEvaluation_pull, pointDegreeAdd_pull]
  rfl

 theorem connectedDegree_continuous (X : BSet G) (hX : IsConn G X) :
    @Continuous _ _ (NT0319R3FiniteReduction.pointedTopology G (piAbModulation G)
      (fun X hX x => connectedPointEvaluation G X hX x) X hX) _
      (connectedDegree d hd hd_cont hd_surj X hX) := by
  let x := Classical.choice hX.1
  letI : TopologicalSpace (orbitAbelianization G X) :=
    (connectedPointEvaluation G X hX x).toEquiv.topologicalSpace
  have hp : Continuous (pointDegreeAdd d hd hd_cont hd_surj x) :=
    pointTopDegree_continuous d hd hd_cont hd_surj x
  have he : Continuous (connectedPointEvaluation G X hX x) := continuous_induced_dom
  have hc : Continuous (fun a : orbitAbelianization G X =>
      pointDegreeAdd d hd hd_cont hd_surj x (connectedPointEvaluation G X hX x a)) := hp.comp he
  exact hc

 theorem connectedDegree_bijective
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
    (h19 : IV_6_ex19.Hyp19All G A)
    (X : BSet G) (hX : IsConn G X) :
    Function.Bijective (connectedDegree d hd hd_cont hd_surj X hX) :=
  (pointTopDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hX _).comp
    (connectedPointEvaluation G X hX _).bijective

end NT0319V2


/- Inline development: NT0319V2R2ConnectedTheta.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
  (Zmod : GModulation G)
  (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
  (A : GModulation G) (v : GModulationHom G A Zmod)
  (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
  (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
  (h19 : IV_6_ex19.Hyp19All G A)

@[reducible] noncomputable def piTopology (X : BSet G) (hX : IsConn G X) :
    TopologicalSpace ((piAbModulation G).obj X) :=
  NT0319R3FiniteReduction.pointedTopology G (piAbModulation G)
    (fun X hX x => connectedPointEvaluation G X hX x) X hX

noncomputable def connectedDegreeEquiv (X : BSet G) (hX : IsConn G X) :
    (piAbModulation G).obj X ≃+ ZHat :=
  AddEquiv.ofBijective (connectedDegree d hd hd_cont hd_surj X hX)
    (connectedDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX)

 theorem connectedDegreeEquiv_symm_continuous (X : BSet G) (hX : IsConn G X) :
    @Continuous _ _ _ (piTopology X hX)
      (connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).symm := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : CompactSpace (orbitAbelianization G X) :=
    NT0319R3FiniteReduction.pointedTopology_compact G (piAbModulation G)
      (fun X hX x => connectedPointEvaluation G X hX x) X hX
  let E : orbitAbelianization G X ≃+ ZHat :=
    connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  have hE : Continuous E := connectedDegree_continuous d hd hd_cont hd_surj X hX
  exact (Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hE).symm.continuous

noncomputable def connectedValuation (X : BSet G) (hX : IsConn G X) : A.obj X →+ ZHat :=
  modelZHatEquiv.toAddMonoidHom.comp ((ιZ X hX).toAddMonoidHom.comp (v.app X))

noncomputable def connectedTheta (X : BSet G) (hX : IsConn G X) :
    A.obj X →+ (piAbModulation G).obj X :=
  (connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).symm.toAddMonoidHom.comp
    (connectedValuation Zmod ιZ A v X hX)

 theorem connectedDegree_theta (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    connectedDegree d hd hd_cont hd_surj X hX
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX a) =
      connectedValuation Zmod ιZ A v X hX a :=
  (connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).apply_symm_apply _

 theorem connectedTheta_push {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (a : A.obj X) :
    connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY (A.push f a) =
      (piAbModulation G).push f
        (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX a) := by
  obtain ⟨x⟩ := hX.1
  apply (connectedDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY).1
  rw [connectedDegree_theta, connectedDegree_push d hd hd_cont hd_surj hX hY f x,
    connectedDegree_theta]
  change modelZHatEquiv (ιZ Y hY (v.app Y (A.push f a))) = _
  have hnat : v.app Y (A.push f a) = Zmod.push f (v.app X a) :=
    DFunLike.congr_fun (v.natural_push f) a
  rw [hnat, (hZ X Y hX hY f x).2, map_nsmul]
  rfl

 theorem connectedTheta_pull {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (a : A.obj Y) :
    connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX (A.pull f a) =
      (piAbModulation G).pull f
        (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY a) := by
  obtain ⟨x⟩ := hX.1
  apply (connectedDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).1
  rw [connectedDegree_theta, connectedDegree_pull d hd hd_cont hd_surj hX hY f x,
    connectedDegree_theta]
  change modelZHatEquiv (ιZ X hX (v.app X (A.pull f a))) = _
  have hnat : v.app X (A.pull f a) = Zmod.pull f (v.app Y a) :=
    DFunLike.congr_fun (v.natural_pull f) a
  rw [hnat, (hZ X Y hX hY f x).1, map_nsmul]
  rfl

 theorem connectedTheta_dense (X : BSet G) (hX : IsConn G X) :
    @DenseRange _ (piTopology X hX) _
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  let E : orbitAbelianization G X ≃+ ZHat :=
    connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  have hV : DenseRange (connectedValuation Zmod ιZ A v X hX) := by
    apply ClassFormation.denseRange_intCast_zHat.mono
    rintro _ ⟨m, rfl⟩
    obtain ⟨V, hInt, _, _, hV⟩ := hv
    have hm := hInt m
    rw [← hV X hX] at hm
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hm
    refine ⟨a, ?_⟩
    change modelZHatEquiv (ιZ X hX (v.app X a)) = (m : ZHat)
    rw [show ιZ X hX (v.app X a) = (m : ZHatModel) from ha, modelZHatEquiv_intCast]
  exact E.symm.surjective.denseRange.comp hV
    (connectedDegreeEquiv_symm_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX)

end NT0319V2


/- Inline development: NT0319V2R2NormResidueEquiv.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification
open LeanNTBench.LocalField
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
  (Zmod : GModulation G)
  (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
  (A : GModulation G) (v : GModulationHom G A Zmod)
  (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
  (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
  (h19 : IV_6_ex19.Hyp19All G A)

include h19 in
 theorem normCover_index_pos {X : BSet G} (c : NormCover G X) :
    0 < (normSubgroup G A c).index := by
  change 0 < (A.push c.map).range.index
  rw [(h19 c.source X c.map c.galois).1]
  exact Nat.card_pos

noncomputable def normResidueEquiv (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    (normQuotientSystem G A X).Level c ≃+ ZMod (normSubgroup G A c).index :=
  let n := (normSubgroup G A c).index
  let hn := normCover_index_pos A h19 c
  let F := valuationResidue d hd Zmod ιZ A v X hX n hn
  let hk : F.ker = normSubgroup G A c :=
    valuationResidue_ker d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 c.map c.galois n hn rfl
  (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F
      (valuationResidue_surjective d hd Zmod ιZ hZ A v hv X hX n hn))

 theorem normResidueEquiv_mk (X : BSet G) (hX : IsConn G X) (c : NormCover G X)
    (a : A.obj X) :
    normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
      (QuotientAddGroup.mk a) =
        valuationResidue d hd Zmod ιZ A v X hX (normSubgroup G A c).index
          (normCover_index_pos A h19 c) a := rfl

end NT0319V2


/- Inline development: NT0319V2R2NormCovers.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19
open NT0315ZHatClassification
open LeanNTBench.LocalField
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
  (Zmod : GModulation G)
  (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
  (A : GModulation G) (v : GModulationHom G A Zmod)
  (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
  (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
  (h19 : IV_6_ex19.Hyp19All G A)


include d hd hd_cont hd_surj Zmod ιZ hZ v hv h18 h19 in
 theorem exists_normCover_index (X : BSet G) (hX : IsConn G X) (n : ℕ) (hn : 0 < n) :
    ∃ c : NormCover G X, (normSubgroup G A c).index = n := by
  let x := Classical.choice hX.1
  let M := pointUnramifiedSubgroup G d hd x n
  have hMo : IsOpen (M : Set G) := pointUnramifiedSubgroup_isOpen G d hd hd_cont hd_surj x n hn
  have hMJ : M ≤ MulAction.stabilizer G x := pointUnramifiedSubgroup_le G d hd x n
  have hIM : inertiaSub G d hd x ≤ M := pointUnramifiedSubgroup_contains_inertia G d hd x n
  let Y := quotObj G M hMo
  let g : Y ⟶ X := quotientPointMor G M hMo x hMJ
  have hg : IsGaloisMap G g := quotientPointMor_isGalois_of_normalizer G M hMo hX x hMJ
    (pointUnramifiedSubgroup_normalized G d hd x n)
  let y : Y.carrier := QuotientGroup.mk 1
  have hgy : g.1 y = x := one_smul G x
  have hstab : MulAction.stabilizer G y = M := quotient_one_stabilizer M
  have hu : ramIdx G d hd g y = 1 := by
    change (inertiaSub G d hd y).relIndex (inertiaSub G d hd (g.1 y)) = 1
    have heq : inertiaSub G d hd y = inertiaSub G d hd x := by
      change dKernel G d hd ⊓ MulAction.stabilizer G y = _
      rw [hstab]
      apply le_antisymm
      · exact inf_le_inf_left _ hMJ
      · exact le_inf inf_le_left hIM
    rw [heq, hgy]
    exact Subgroup.relIndex_self _
  have he := NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d hd g y
  rw [hu, one_mul, hgy, hstab, pointUnramifiedSubgroup_index G d hd hd_surj x n hn] at he
  refine ⟨⟨Y, g, hg⟩, ?_⟩
  exact (norm_index_eq_inertiaDeg d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 g hg y).trans he.symm

end NT0319V2


/- Inline development: NT0319V2R2DegreeNormLevel.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification LeanNTBench.LocalField
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
  (Zmod : GModulation G)
  (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
  (A : GModulation G) (v : GModulationHom G A Zmod)
  (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
  (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
  (h19 : IV_6_ex19.Hyp19All G A)


noncomputable def degreeNormLevel (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    (piAbModulation G).obj X →+ (normQuotientSystem G A X).Level c :=
  (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).symm.toAddMonoidHom.comp
    ((zHatReduction (normSubgroup G A c).index (normCover_index_pos A h19 c)).toAddMonoidHom.comp
      (connectedDegree d hd hd_cont hd_surj X hX))

 theorem degreeNormLevel_residue (X : BSet G) (hX : IsConn G X) (c : NormCover G X)
    (a : (piAbModulation G).obj X) :
    normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
      (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c a) =
      zHatReduction (normSubgroup G A c).index (normCover_index_pos A h19 c)
        (connectedDegree d hd hd_cont hd_surj X hX a) :=
  (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).apply_symm_apply _

 theorem degreeNormLevel_theta (X : BSet G) (hX : IsConn G X) (c : NormCover G X)
    (a : A.obj X) :
    degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX a) =
      QuotientAddGroup.mk a := by
  apply (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).injective
  rw [degreeNormLevel_residue, connectedDegree_theta, normResidueEquiv_mk]
  rfl

 theorem degreeNormLevel_continuous (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    @Continuous _ _ (piTopology X hX) ⊥
      (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  let n := (normSubgroup G A c).index
  letI : TopologicalSpace (ZMod n) := ⊥
  letI : DiscreteTopology (ZMod n) := ⟨rfl⟩
  letI : TopologicalSpace ((normQuotientSystem G A X).Level c) := ⊥
  have hE : Continuous
      (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).symm :=
    continuous_of_discreteTopology
  have hD : Continuous (fun a : orbitAbelianization G X =>
      connectedDegree d hd hd_cont hd_surj X hX a) :=
    connectedDegree_continuous d hd hd_cont hd_surj X hX
  have hc : Continuous (fun a : orbitAbelianization G X =>
      (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).symm
        (zHatReduction n (normCover_index_pos A h19 c)
          (connectedDegree d hd hd_cont hd_surj X hX a))) :=
    hE.comp ((zHatReduction n (normCover_index_pos A h19 c)).continuous.comp hD)
  exact hc

 theorem degreeNormLevel_surjective (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    Function.Surjective
      (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c) :=
  (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).symm.surjective.comp
    ((NT0315Profinite.zHatReduction_surjective _ (normCover_index_pos A h19 c)).comp
      (connectedDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).2)

 theorem degreeNormLevel_separates (X : BSet G) (hX : IsConn G X)
    (a b : (piAbModulation G).obj X)
    (hab : ∀ c : NormCover G X,
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c a =
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c b) : a = b := by
  apply (connectedDegree_bijective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX).1
  apply ZHat.ext
  intro n hn
  obtain ⟨c, hc⟩ := exists_normCover_index d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX n hn
  have he := congrArg (normResidueEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c) (hab c)
  rw [degreeNormLevel_residue, degreeNormLevel_residue] at he
  subst n
  exact he

 theorem degreeNormLevel_compatible (X : BSet G) (hX : IsConn G X)
    {c e : NormCover G X} (h : c ≤ e) (a : (piAbModulation G).obj X) :
    (normQuotientSystem G A X).transition h
      (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX e a) =
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c a := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  letI : TopologicalSpace ((normQuotientSystem G A X).Level c) := ⊥
  letI : TopologicalSpace ((normQuotientSystem G A X).Level e) := ⊥
  letI : DiscreteTopology ((normQuotientSystem G A X).Level c) := ⟨rfl⟩
  letI : DiscreteTopology ((normQuotientSystem G A X).Level e) := ⟨rfl⟩
  have hleft : Continuous (fun a : orbitAbelianization G X =>
      (normQuotientSystem G A X).transition h
        (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX e a)) :=
    continuous_of_discreteTopology.comp
      (degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX e)
  have hright : Continuous (fun a : orbitAbelianization G X =>
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c a) :=
    degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
  have htheta : DenseRange (fun b : A.obj X =>
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX b : orbitAbelianization G X)) :=
    connectedTheta_dense d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  have heq := htheta.equalizer
    hleft hright (by
      funext b
      simp only [Function.comp_apply, degreeNormLevel_theta]
      rfl)
  exact congrFun heq a

end NT0319V2


/- Inline development: NT0319V2R2ExactComparison.lean. -/

namespace NT0319V2
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory ClassFormation
open NT0315ZHatClassification LeanNTBench.LocalField
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
  (Zmod : GModulation G)
  (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
  (A : GModulation G) (v : GModulationHom G A Zmod)
  (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
  (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v)
  (h19 : IV_6_ex19.Hyp19All G A)



include d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 in
 theorem connectedPi_pull_continuous {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) :
    @Continuous _ _ (piTopology Y hY) (piTopology X hX) ((piAbModulation G).pull f) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  letI : TopologicalSpace (orbitAbelianization G Y) := piTopology Y hY
  letI : TopologicalSpace ((piAbModulation G).obj Y) := piTopology Y hY
  let E : orbitAbelianization G X ≃+ ZHat :=
    connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  let x := Classical.choice hX.1
  have hD : Continuous (fun a : orbitAbelianization G Y =>
      connectedDegree d hd hd_cont hd_surj Y hY a) :=
    connectedDegree_continuous d hd hd_cont hd_surj Y hY
  have hE : Continuous E.symm :=
    connectedDegreeEquiv_symm_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  have hc := hE.comp (hD.const_smul (ramIdx G d hd f x))
  have he : (fun a : orbitAbelianization G Y => E.symm
      (ramIdx G d hd f x • connectedDegree d hd hd_cont hd_surj Y hY a)) =
      orbitAbelianizationPull G f := by
    funext a
    apply E.injective
    rw [E.apply_symm_apply]
    exact (connectedDegree_pull d hd hd_cont hd_surj hX hY f x a).symm
  dsimp only [Function.comp_def] at hc
  rw [he] at hc
  exact hc

include d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 in
 theorem connectedPi_push_continuous {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) :
    @Continuous _ _ (piTopology X hX) (piTopology Y hY) ((piAbModulation G).push f) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  letI : TopologicalSpace (orbitAbelianization G Y) := piTopology Y hY
  letI : TopologicalSpace ((piAbModulation G).obj Y) := piTopology Y hY
  let E : orbitAbelianization G Y ≃+ ZHat :=
    connectedDegreeEquiv d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY
  let x := Classical.choice hX.1
  have hD : Continuous (fun a : orbitAbelianization G X =>
      connectedDegree d hd hd_cont hd_surj X hX a) :=
    connectedDegree_continuous d hd hd_cont hd_surj X hX
  have hE : Continuous E.symm :=
    connectedDegreeEquiv_symm_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY
  have hc := hE.comp (hD.const_smul (inertiaDeg G d f x))
  have he : (fun a : orbitAbelianization G X => E.symm
      (inertiaDeg G d f x • connectedDegree d hd hd_cont hd_surj X hX a)) =
      orbitAbelianizationPush G f := by
    funext a
    apply E.injective
    rw [E.apply_symm_apply]
    exact (connectedDegree_push d hd hd_cont hd_surj hX hY f x a).symm
  dsimp only [Function.comp_def] at hc
  rw [he] at hc
  exact hc

 theorem degreeNormLevel_pull {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (c : NormCover G X) (a : (piAbModulation G).obj Y) :
    degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
      ((piAbModulation G).pull f a) =
      (normPullSystemHom G A f hX hY).level c
        (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY
          ((normPullSystemHom G A f hX hY).index c) a) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  letI : TopologicalSpace (orbitAbelianization G Y) := piTopology Y hY
  letI : TopologicalSpace ((piAbModulation G).obj Y) := piTopology Y hY
  let e := (normPullSystemHom G A f hX hY).index c
  letI : TopologicalSpace ((normQuotientSystem G A X).Level c) := ⊥
  letI : TopologicalSpace ((normQuotientSystem G A Y).Level e) := ⊥
  letI : DiscreteTopology ((normQuotientSystem G A X).Level c) := ⟨rfl⟩
  letI : DiscreteTopology ((normQuotientSystem G A Y).Level e) := ⟨rfl⟩
  have hleft : Continuous (fun a : orbitAbelianization G Y =>
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c
        (orbitAbelianizationPull G f a)) :=
    (degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX c).comp
      (connectedPi_pull_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hX hY f)
  have hright : Continuous (fun a : orbitAbelianization G Y =>
      (normPullSystemHom G A f hX hY).level c
        (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY e a)) :=
    continuous_of_discreteTopology.comp
      (degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY e)
  have htheta : DenseRange (fun b : A.obj Y =>
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY b : orbitAbelianization G Y)) :=
    connectedTheta_dense d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY
  have heq := htheta.equalizer
    hleft hright (by
      funext b
      dsimp only [Function.comp_apply]
      have hn := connectedTheta_pull d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hX hY f b
      change connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX (A.pull f b) =
        orbitAbelianizationPull G f
          (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY b) at hn
      rw [← hn, degreeNormLevel_theta, degreeNormLevel_theta]
      rfl)
  exact congrFun heq a

 theorem degreeNormLevel_push {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (c : NormCover G Y) (a : (piAbModulation G).obj X) :
    degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY c
      ((piAbModulation G).push f a) =
      (normPushSystemHom G A f (canonicalPushRefinement G f hX)).level c
        (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
          ((normPushSystemHom G A f (canonicalPushRefinement G f hX)).index c) a) := by
  letI : TopologicalSpace (orbitAbelianization G X) := piTopology X hX
  letI : TopologicalSpace ((piAbModulation G).obj X) := piTopology X hX
  letI : TopologicalSpace (orbitAbelianization G Y) := piTopology Y hY
  letI : TopologicalSpace ((piAbModulation G).obj Y) := piTopology Y hY
  let e := (normPushSystemHom G A f (canonicalPushRefinement G f hX)).index c
  letI : TopologicalSpace ((normQuotientSystem G A Y).Level c) := ⊥
  letI : TopologicalSpace ((normQuotientSystem G A X).Level e) := ⊥
  letI : DiscreteTopology ((normQuotientSystem G A Y).Level c) := ⟨rfl⟩
  letI : DiscreteTopology ((normQuotientSystem G A X).Level e) := ⟨rfl⟩
  have hleft : Continuous (fun a : orbitAbelianization G X =>
      degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY c
        (orbitAbelianizationPush G f a)) :=
    (degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY c).comp
      (connectedPi_push_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hX hY f)
  have hright : Continuous (fun a : orbitAbelianization G X =>
      (normPushSystemHom G A f (canonicalPushRefinement G f hX)).level c
        (degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX e a)) :=
    continuous_of_discreteTopology.comp
      (degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX e)
  have htheta : DenseRange (fun b : A.obj X =>
      (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX b : orbitAbelianization G X)) :=
    connectedTheta_dense d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX
  have heq := htheta.equalizer
    hleft hright (by
      funext b
      dsimp only [Function.comp_apply]
      have hn := connectedTheta_push d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 hX hY f b
      change connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 Y hY (A.push f b) =
        orbitAbelianizationPush G f
          (connectedTheta d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19 X hX b) at hn
      rw [← hn, degreeNormLevel_theta, degreeNormLevel_theta]
      rfl)
  exact congrFun heq a

noncomputable def exactNormComparison :
    NT0319R3FiniteReduction.NormQuotientComparisonData G A (piAbModulation G)
      (fun X hX x => connectedPointEvaluation G X hX x) where
  level := degreeNormLevel d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  compatible := degreeNormLevel_compatible d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  continuous_level := degreeNormLevel_continuous d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  surjective_level := degreeNormLevel_surjective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  separates := degreeNormLevel_separates d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  pull := degreeNormLevel_pull d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19
  push := degreeNormLevel_push d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19

end NT0319V2

namespace Neukirch_ANT_IV_6_Ex20
namespace Sec6B

open scoped BigOperators
universe u v

open LeanNTBench.ClassField.Sec6B

namespace IV_6_ex20
open IV_6_common LeanNTBench.ClassField.Sec6B.IV_6_ex20 CategoryTheory
open LeanNTBench.LocalField

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- **Neukirch IV.§6, Exercise 20** (book p. 310).

"Under the hypotheses of exercise 18 and 19 one obtains a canonical homomorphism
of `G`-modulations `A → π^{ab}` whose kernel is the `G`-modulation `NA` of
universal norms (see exercise 13).  It induces an isomorphism
`Â → π^{ab}` of the completion `Â` of `A` (see exercise 14)."

Encoding.  Under `Hyp18` and `Hyp19` (with `v` a henselian valuation of `A`),
the `π^{ab}`-modulation is the CONCRETE canonical construction of Exercise 12
(`piAbModulation G` from `Common.ClassField.PiAbModulation`: objectwise the
topological abelianization of point stabilizers, pull = transfer, push =
inclusion), and a completion `Ahat` of `A` with its completion homomorphism
`cmpl : A → Â` (Ex 14) is given by hypothesis.  SECOND-ROUND REPAIR
(2026-10-23, user-approved): `Hyp19` is strengthened to `Hyp19All` — the norm
index at EVERY Galois map equals `#(deck)^ab` (the book's own formula
`#A(Y)/f_*A(X) = #G(X|Y)^ab`, which the cyclic-only/fiber-cardinality
narrowing had weakened) and the push kernel is generated by all `(σ*−1)`; the
twice-narrowed form was refuted by a gate-verified A5 × Ẑ counterexample
(metadata/NT-0319-counterexample-v2.lean).  Under `Hyp18` and `Hyp19All`
(with `v` a henselian valuation of `A`), there is:
* a homomorphism of modulations `Θ : A → π^{ab}` whose kernel, on every connected
  `X`, is the universal-norm subgroup `NA(X) = ⋂_{g : Y → X Galois} g_* A(Y)`
  (Ex 13);
* an isomorphism of modulations `Ψ : Â ≅ π^{ab}` (all components bijective) with
  `Ψ ∘ cmpl = Θ`, i.e. `Θ` factors through the completion as the induced
  isomorphism `Â ⭢ π^{ab}`.  At each connected object, `hcompletion` identifies
  `Ahat(X)` with the actual subgroup of compatible families in
`∏_{Y → X Galois} A(X)/N_{Y|X}A(Y)`; the identification intertwines the
canonical pull and push maps and sends `cmpl` to quotient classes. -/
theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v) (h19 : IV_6_ex19.Hyp19All G A)
    -- the completion Â of A with its completion homomorphism (Ex 14)
    (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hcompletion : IsUniversalNormCompletion G A Ahat cmpl) :
    ∃ (Θ : GModulationHom G A (piAbModulation G))
      (Ψ : GModulationHom G Ahat (piAbModulation G)),
      -- ker Θ = NA (modulation of universal norms) on connected objects
      (∀ X : BSet G, IsConn G X →
        (Θ.app X).ker =
          ⨅ (Y : BSet G) (g : Y ⟶ X) (_ : IsGaloisMap G g), (A.push g).range) ∧
      -- Ψ : Â ≅ π^{ab} is an isomorphism of modulations
      (∀ X : BSet G, Function.Bijective (Ψ.app X)) ∧
      -- Θ factors through the completion as Ψ (so Θ induces Â ⭢ π^{ab})
      (∀ X : BSet G, (Ψ.app X).comp (cmpl.app X) = Θ.app X) := by
  exact NT0319R3FiniteReduction.conclusion_of_normQuotientComparison
    (NT0319V2.exactNormComparison d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18 h19)
    Ahat cmpl hcompletion

end IV_6_ex20

end Sec6B

end Neukirch_ANT_IV_6_Ex20

#print axioms Neukirch_ANT_IV_6_Ex20.Sec6B.IV_6_ex20.statement
