import Mathlib
import Common.ClassField.Modulation

/-!
NT0319: a concrete counterexample to the current benchmark statement.

The final theorem NT0319R3StatementAudit.exact_statement_false negates the
EXACT Bench theorem type for A5 × Ẑ. All premises are constructed. This file
is a counterexample certificate, not a positive solution to the benchmark.
The authority file is Bench/hard_unproved/Neukirch_ANT_IV_6_Ex20.lean.

Reused proof-only source is inlined below with its original attribution.
The graph-cycle valued base uses the NT0318 round-5 worker's development;
the integer-value-to-Hyp18 construction and fixed-point obstruction are
NT0319 round-3 work. The actual Zmod, pi-ab modulation and norm completion
use the attributed verified reference proofs and constructions.
-/

/- Valued graph base: includes original NT0318 worker source attribution. -/
section NT0319CounterexampleGraph


/- Inlined from Common/ClassField/DegreeModulation.lean, preserving source attribution. -/
section NT0319Inline1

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

end NT0319Inline1


/- Inlined from Common/ClassField/ModulationReciprocity.lean, preserving source attribution. -/
section NT0319Inline2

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

end NT0319Inline2


/- Inlined from .workspace/tmp/NT0318R2VerifiedPartial-20261021.lean, preserving source attribution. -/
section NT0319Inline3
/- Only the deck/fiber, profinite degree, and index pieces of the attributed R2 archive are used. -/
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

section NT0318Inline63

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



end NT0318Inline63
end NT0319Inline3


/- Inlined from .workspace/tmp/NT0318R4ProductModulation.lean, preserving source attribution. -/
section NT0319Inline4

/-! Products of modulations and preservation of the cyclic norm index. -/
namespace NT0318R4ProductModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

noncomputable def product (A E : GModulation G) : GModulation G where
  obj X := AddCommGrpCat.of (A.obj X × E.obj X)
  pull f := (A.pull f).prodMap (E.pull f)
  push f := (A.push f).prodMap (E.push f)
  pull_id X := by ext p <;> simp [A.pull_id,E.pull_id]
  push_id X := by ext p <;> simp [A.push_id,E.push_id]
  pull_comp f g := by ext p <;> simp [A.pull_comp,E.pull_comp]
  push_comp f g := by ext p <;> simp [A.push_comp,E.push_comp]
  additive i j h := by
    have hA := A.additive i j h
    have hE := E.additive i j h
    constructor
    · intro a b hab
      apply Prod.ext
      · apply hA.1
        exact congrArg (fun z => (z.1.1,z.2.1)) hab
      · apply hE.1
        exact congrArg (fun z => (z.1.2,z.2.2)) hab
    · intro p
      obtain ⟨a,ha⟩ := hA.2 (p.1.1,p.2.1)
      obtain ⟨e,he⟩ := hE.2 (p.1.2,p.2.2)
      refine ⟨(a,e),?_⟩
      change ((A.pull i a,E.pull i e),(A.pull j a,E.pull j e)) = p
      have hai : A.pull i a = p.1.1 := congrArg Prod.fst ha
      have haj : A.pull j a = p.2.1 := congrArg Prod.snd ha
      have hei : E.pull i e = p.1.2 := congrArg Prod.fst he
      have hej : E.pull j e = p.2.2 := congrArg Prod.snd he
      exact Prod.ext
        (Prod.ext hai hei) (Prod.ext haj hej)
  mackey g' f' f g h := by
    have hA := A.mackey g' f' f g h
    have hE := E.mackey g' f' f g h
    apply AddMonoidHom.ext
    intro p
    exact Prod.ext (DFunLike.congr_fun hA p.1) (DFunLike.congr_fun hE p.2)

@[simp] theorem product_pull (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : (product A E).obj Y) :
    (product A E).pull f a = (A.pull f a.1,E.pull f a.2) := rfl

@[simp] theorem product_push (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : (product A E).obj X) :
    (product A E).push f a = (A.push f a.1,E.push f a.2) := rfl

theorem push_range_product (A E : GModulation G) {X Y : BSet G} (f : X ⟶ Y) :
    ((product A E).push f).range = (A.push f).range.prod (E.push f).range := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨e,he⟩⟩
    exact ⟨(a,e),Prod.ext ha he⟩

theorem cyclic_index_unchanged (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hE : Function.Surjective (E.push f)) :
    ((product A E).push f).range.index = (A.push f).range.index := by
  rw [push_range_product]
  calc
    _ = (A.push f).range.index * (E.push f).range.index :=
      AddSubgroup.index_prod (A.push f).range (E.push f).range
    _ = _ := by rw [AddMonoidHom.range_eq_top.mpr hE,AddSubgroup.index_top,mul_one]

theorem cyclic_kernel_exact_product (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (e : ↥(deck G f))
    (hA : (A.push f).ker = ((A.pull (deckMor G f e)) - AddMonoidHom.id _).range)
    (hE : (E.push f).ker = ((E.pull (deckMor G f e)) - AddMonoidHom.id _).range) :
    ((product A E).push f).ker =
      (((product A E).pull (deckMor G f e)) - AddMonoidHom.id _).range := by
  ext p
  constructor
  · intro hp
    have hpa : p.1 ∈ (A.push f).ker := congrArg Prod.fst hp
    have hpe : p.2 ∈ (E.push f).ker := congrArg Prod.snd hp
    rw [hA] at hpa
    rw [hE] at hpe
    obtain ⟨a,ha⟩ := hpa
    obtain ⟨e,he⟩ := hpe
    exact ⟨(a,e),Prod.ext ha he⟩
  · rintro ⟨a,rfl⟩
    apply Prod.ext
    · have hh : A.pull (deckMor G f e) a.1 - a.1 ∈ (A.push f).ker := by
        rw [hA]; exact ⟨a.1,rfl⟩
      exact hh
    · have hh : E.pull (deckMor G f e) a.2 - a.2 ∈ (E.push f).ker := by
        rw [hE]; exact ⟨a.2,rfl⟩
      exact hh

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem hyp19_product (A E : GModulation G) (hA : IV_6_ex19.Hyp19 G A)
    (hE : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      ∀ e : ↥(deck G f), (∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n) →
        Function.Surjective (E.push f) ∧
        (E.push f).ker = ((E.pull (deckMor G f e)) - AddMonoidHom.id _).range) :
    IV_6_ex19.Hyp19 G (product A E) := by
  intro X Y f hf e he y
  have ha := hA X Y f hf e he y
  have he' := hE X Y f hf e he
  exact ⟨(cyclic_index_unchanged A E f he'.1).trans ha.1,
    cyclic_kernel_exact_product A E f e ha.2 he'.2⟩

noncomputable def valuation (A E Z : GModulation G) (v : GModulationHom G A Z) :
    GModulationHom G (product A E) Z where
  app X := (v.app X).comp (AddMonoidHom.fst _ _)
  natural_pull f := by
    apply AddMonoidHom.ext
    intro p
    exact DFunLike.congr_fun (v.natural_pull f) p.1
  natural_push f := by
    apply AddMonoidHom.ext
    intro p
    exact DFunLike.congr_fun (v.natural_push f) p.1

@[simp] theorem valuation_apply (A E Z : GModulation G) (v : GModulationHom G A Z)
    (X : BSet G) (a : (product A E).obj X) :
    (valuation A E Z v).app X a = v.app X a.1 := rfl

theorem henselian_product
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Z : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    (A E : GModulation G) (v : GModulationHom G A Z)
    (hv : IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A v) :
    IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ (product A E) (valuation A E Z v) := by
  obtain ⟨H,hint,hmod,hdiv,himage⟩ := hv
  refine ⟨H,hint,hmod,hdiv,?_⟩
  intro X hX
  rw [← himage X hX]
  congr 1
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.1,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(a,0),rfl⟩

end NT0318R4ProductModulation

end NT0319Inline4


/- Inlined from .workspace/tmp/NT0318R4KernelModulation.lean, preserving source attribution. -/
section NT0319Inline5

/-! Kernels are taken inside the category of all modulations. This is
proof-only infrastructure for the graph-cycle model considered in round 4. -/
namespace NT0318R4KernelModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {M N : GModulation G} (v : GModulationHom G M N)

noncomputable def pull {X Y : BSet G} (f : X ⟶ Y) :
    (v.app Y).ker →+ (v.app X).ker where
  toFun a := ⟨M.pull f a.1,by
    have hh := DFunLike.congr_fun (v.natural_pull f) a.1
    change v.app X (M.pull f a.1) = 0
    change v.app X (M.pull f a.1) = N.pull f (v.app Y a.1) at hh
    rw [a.2, map_zero] at hh
    exact hh⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

noncomputable def push {X Y : BSet G} (f : X ⟶ Y) :
    (v.app X).ker →+ (v.app Y).ker where
  toFun a := ⟨M.push f a.1,by
    have hh := DFunLike.congr_fun (v.natural_push f) a.1
    change v.app Y (M.push f a.1) = 0
    change v.app Y (M.push f a.1) = N.push f (v.app X a.1) at hh
    rw [a.2, map_zero] at hh
    exact hh⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem additive {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun c : (v.app Z).ker => (pull v i c,pull v j c)) := by
  obtain ⟨hi,hs⟩ := M.additive i j h
  constructor
  · intro a b he
    apply Subtype.ext
    apply hi
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst he))
      (congrArg Subtype.val (congrArg Prod.snd he))
  · intro ab
    obtain ⟨c,hc⟩ := hs (ab.1.1,ab.2.1)
    have hzero : v.app Z c = 0 := by
      apply (N.additive i j h).1
      apply Prod.ext
      · have hn := DFunLike.congr_fun (v.natural_pull i) c
        have hm := congrArg Prod.fst hc
        have hm' : M.pull i c = ab.1.1 := by simpa using hm
        change v.app X (M.pull i c) = N.pull i (v.app Z c) at hn
        rw [hm', ab.1.2] at hn
        change N.pull i (v.app Z c) = N.pull i 0
        rw [map_zero]
        exact hn.symm
      · have hn := DFunLike.congr_fun (v.natural_pull j) c
        have hm := congrArg Prod.snd hc
        have hm' : M.pull j c = ab.2.1 := by simpa using hm
        change v.app Y (M.pull j c) = N.pull j (v.app Z c) at hn
        rw [hm', ab.2.2] at hn
        change N.pull j (v.app Z c) = N.pull j 0
        rw [map_zero]
        exact hn.symm
    refine ⟨⟨c,hzero⟩,?_⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hc))
      (Subtype.ext (congrArg Prod.snd hc))

noncomputable def modulation : GModulation G where
  obj X := AddCommGrpCat.of (v.app X).ker
  pull f := pull v f
  push f := push v f
  pull_id X := by
    ext a
    change (M.pull (𝟙 X)) a.1 = (AddMonoidHom.id _) a.1
    exact DFunLike.congr_fun (M.pull_id X) a.1
  push_id X := by
    ext a
    change (M.push (𝟙 X)) a.1 = (AddMonoidHom.id _) a.1
    exact DFunLike.congr_fun (M.push_id X) a.1
  pull_comp f g := by
    ext a
    change ((M.pull (f ≫ g)) a.1) = (((M.pull f).comp (M.pull g)) a.1)
    exact DFunLike.congr_fun (M.pull_comp f g) a.1
  push_comp f g := by
    ext a
    change ((M.push (f ≫ g)) a.1) = (((M.push g).comp (M.push f)) a.1)
    exact DFunLike.congr_fun (M.push_comp f g) a.1
  additive i j h := additive v i j h
  mackey g' f' f g h := by
    ext a
    change ((M.push f').comp (M.pull g') a.1) =
      ((M.pull g).comp (M.push f) a.1)
    exact DFunLike.congr_fun (M.mackey g' f' f g h) a.1

theorem pull_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective (M.pull f)) :
    Function.Injective ((modulation v).pull f) := by
  intro a b hab
  exact Subtype.ext (hf (congrArg Subtype.val hab))

end NT0318R4KernelModulation

end NT0319Inline5


/- Inlined from .workspace/tmp/NT0318R4FixedPointModulation.lean, preserving source attribution. -/
section NT0319Inline6

/-! Round 4 diagnostic: fixed points of a subgroup form a finite-set
construction with pullback and fiber-sum push. -/
namespace NT0318R4FixedPointModulation

attribute [local instance] Classical.propDecidable

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open scoped BigOperators

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
variable (R : Subgroup G) (C : Type u) [AddCommGroup C]

abbrev Fixed (X : BSet G) := {x : X.carrier // ∀ r ∈ R, r • x = x}

instance fixedFinite (X : BSet G) : Finite (Fixed R X) :=
  Finite.of_injective (fun x : Fixed R X => x.1) Subtype.val_injective

noncomputable instance fixedFintype (X : BSet G) : Fintype (Fixed R X) :=
  Fintype.ofFinite _

def fixedMap {X Y : BSet G} (f : X ⟶ Y) : Fixed R X → Fixed R Y :=
  fun x => ⟨f.1 x.1, fun r hr => by rw [← f.2, x.2 r hr]⟩

noncomputable def pull {X Y : BSet G} (f : X ⟶ Y) :
    (Fixed R Y → C) →+ (Fixed R X → C) where
  toFun a x := a (fixedMap R f x)
  map_zero' := by ext; rfl
  map_add' a b := by ext; rfl

noncomputable def push {X Y : BSet G} (f : X ⟶ Y) :
    (Fixed R X → C) →+ (Fixed R Y → C) := by
  classical
  exact
    { toFun := fun a y =>
        ∑ x ∈ Finset.univ.filter (fun x : Fixed R X => fixedMap R f x = y), a x
      map_zero' := by ext; simp
      map_add' := by
        intro a b
        ext y
        simp only [Pi.add_apply, Finset.sum_add_distrib] }

@[simp] theorem pull_apply {X Y : BSet G} (f : X ⟶ Y)
    (a : Fixed R Y → C) (x : Fixed R X) :
    pull R C f a x = a (fixedMap R f x) := rfl

@[simp] theorem push_apply {X Y : BSet G} (f : X ⟶ Y)
    (a : Fixed R X → C) (y : Fixed R Y) :
    push R C f a y =
      ∑ x ∈ Finset.univ.filter (fun x : Fixed R X => fixedMap R f x = y), a x := by
  classical
  rfl

theorem fixed_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hc : IsCartesianSq G X Y X' Y' g' f' f g)
    (a : Fixed R X) (b : Fixed R Y')
    (hab : fixedMap R f a = fixedMap R g b) :
    ∃! w : Fixed R X', fixedMap R g' w = a ∧ fixedMap R f' w = b := by
  obtain ⟨w, hw, hu⟩ := hc.2 a.1 b.1 (congrArg Subtype.val hab)
  have hfix : ∀ r ∈ R, r • w = w := by
    intro r hr
    apply hu
    constructor
    · change g'.1 (r • w) = a.1
      rw [g'.2, hw.1, a.2 r hr]
    · change f'.1 (r • w) = b.1
      rw [f'.2, hw.2, b.2 r hr]
  refine ⟨⟨w, hfix⟩, ?_, ?_⟩
  · exact ⟨Subtype.ext hw.1, Subtype.ext hw.2⟩
  · intro z hz
    apply Subtype.ext
    exact hu z.1 ⟨congrArg Subtype.val hz.1, congrArg Subtype.val hz.2⟩

theorem mackey {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hc : IsCartesianSq G X Y X' Y' g' f' f g) :
    (push R C f').comp (pull R C g') =
      (pull R C g).comp (push R C f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext b
  simp only [AddMonoidHom.comp_apply, pull_apply, push_apply]
  apply Finset.sum_bij (fun w _ => fixedMap R g' w)
  · intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    exact (hc.1 w.1).trans (congrArg (fun z : Y'.carrier => g.1 z)
      (congrArg Subtype.val (Finset.mem_filter.mp hw).2))
  · intro w₁ hw₁ w₂ hw₂ he
    apply Subtype.ext
    have hbase : f.1 (g'.1 w₁.1) = g.1 b.1 := by
      calc
        f.1 (g'.1 w₁.1) = g.1 (f'.1 w₁.1) := hc.1 w₁.1
        _ = g.1 b.1 := congrArg g.1 (congrArg Subtype.val (Finset.mem_filter.mp hw₁).2)
    obtain ⟨w, hw, hu⟩ := hc.2 (g'.1 w₁.1) b.1 hbase
    have h₁ := hu w₁.1 ⟨rfl, congrArg Subtype.val (Finset.mem_filter.mp hw₁).2⟩
    have h₂ := hu w₂.1 ⟨(congrArg Subtype.val he).symm,
      congrArg Subtype.val (Finset.mem_filter.mp hw₂).2⟩
    exact h₁.trans h₂.symm
  · intro x hx
    have hbase : f.1 x.1 = g.1 b.1 := congrArg Subtype.val (Finset.mem_filter.mp hx).2
    obtain ⟨w, hw, _⟩ := fixed_cartesian R g' f' f g hc x b
      (by
        apply Subtype.ext
        exact hbase)
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, hw.1⟩
  · intro w hw
    rfl

theorem pull_identity (X : BSet G) : pull R C (𝟙 X) = AddMonoidHom.id _ := by
  rfl

theorem pull_composition {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull R C (f ≫ g) = (pull R C f).comp (pull R C g) := by
  rfl

theorem push_identity (X : BSet G) : push R C (𝟙 X) = AddMonoidHom.id _ := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext x
  change (∑ z ∈ Finset.univ.filter (fun z : Fixed R X => z = x), a z) = a x
  rw [Finset.sum_filter]
  exact Finset.sum_ite_eq_of_mem' _ x a (Finset.mem_univ x)

theorem push_composition {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    push R C (f ≫ g) = (push R C g).comp (push R C f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext z
  simp only [AddMonoidHom.comp_apply, push_apply]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Fixed R X))
      (Finset.univ.filter (fun y : Fixed R Y => fixedMap R g y = z))
      (fixedMap R f) a).symm

theorem fixedMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) : Function.Injective (fixedMap R f) := by
  intro a b h
  exact Subtype.ext (hf (congrArg Subtype.val h))

theorem fixedMap_preimage {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (y : Fixed R Y) (x : X.carrier)
    (hx : f.1 x = y.1) : ∃ a : Fixed R X, fixedMap R f a = y := by
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  intro r hr
  apply hf
  rw [f.2, hx, y.2 r hr]

theorem fixed_disjoint_union {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective
      (Sum.elim (fixedMap R i) (fixedMap R j) : Fixed R X ⊕ Fixed R Y → Fixed R Z) := by
  constructor
  · intro a b he
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (fixedMap_injective R i h.1 he)
    · exact False.elim (h.2.2.2 a.1 b.1 (congrArg Subtype.val he))
    · exact False.elim (h.2.2.2 b.1 a.1 (congrArg Subtype.val he).symm)
    · exact congrArg Sum.inr (fixedMap_injective R j h.2.1 he)
  · intro z
    rcases h.2.2.1 z.1 with ⟨x,hx⟩ | ⟨y,hy⟩
    · obtain ⟨a,ha⟩ := fixedMap_preimage R i h.1 z x hx
      exact ⟨Sum.inl a,ha⟩
    · obtain ⟨a,ha⟩ := fixedMap_preimage R j h.2.1 z y hy
      exact ⟨Sum.inr a,ha⟩

theorem additive {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun c : Fixed R Z → C => (pull R C i c, pull R C j c)) := by
  let e : Fixed R X ⊕ Fixed R Y ≃ Fixed R Z :=
    Equiv.ofBijective _ (fixed_disjoint_union R i j h)
  constructor
  · intro a b he
    funext z
    obtain ⟨x|y,rfl⟩ := e.surjective z
    · exact congrFun (congrArg Prod.fst he) x
    · exact congrFun (congrArg Prod.snd he) y
  · intro ab
    refine ⟨fun z => Sum.elim ab.1 ab.2 (e.symm z), ?_⟩
    apply Prod.ext
    · funext x
      change Sum.elim ab.1 ab.2 (e.symm (e (Sum.inl x))) = ab.1 x
      rw [e.symm_apply_apply]
      rfl
    · funext y
      change Sum.elim ab.1 ab.2 (e.symm (e (Sum.inr y))) = ab.2 y
      rw [e.symm_apply_apply]
      rfl

theorem push_single {X Y : BSet G} (f : X ⟶ Y) (x : Fixed R X) (c : C) :
    push R C f (Pi.single x c) = Pi.single (fixedMap R f x) c := by
  classical
  funext y
  rw [push_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single x]
  · by_cases h : fixedMap R f x = y
    · rw [if_pos h, h]
      simp
    · simp [h, Pi.single_apply]
  · intro b _ hbx
    simp [Pi.single_apply, Ne.symm hbx]
  · simp

theorem push_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective (fixedMap R f)) : Function.Surjective (push R C f) := by
  classical
  intro b
  have hsingle : ∀ y : Fixed R Y, Pi.single y (b y) ∈ (push R C f).range := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨Pi.single x (b (fixedMap R f x)), push_single R C f x _⟩
  have hsum : b = ∑ y : Fixed R Y, Pi.single y (b y) := by
    funext y
    simp [Pi.single_apply, Finset.sum_ite_eq]
  rw [hsum]
  exact AddSubgroup.sum_mem _ (fun y _ => hsingle y)

noncomputable def modulation : GModulation G where
  obj X := AddCommGrpCat.of (Fixed R X → C)
  pull f := pull R C f
  push f := push R C f
  pull_id := pull_identity R C
  push_id := push_identity R C
  pull_comp := pull_composition R C
  push_comp := push_composition R C
  additive _ _ h := additive R C _ _ h
  mackey _ _ _ _ h := mackey R C _ _ _ _ h


end NT0318R4FixedPointModulation

end NT0319Inline6


/- Inlined from .workspace/tmp/NT0318R4GraphCycles.lean, preserving source attribution. -/
section NT0319Inline7

/-! A graph-cycle modulation associated with two chosen elements of G.
The graph has vertex set X and two directed edge labels. This constructs
the complete modulation, not the remaining valued class-formation data. -/
namespace NT0318R4GraphCycles
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0318R4FixedPointModulation NT0318R4ProductModulation
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (C : Type u) [AddCommGroup C]

abbrev Vertices (X : BSet G) := Fixed (⊥ : Subgroup G) X
noncomputable abbrev functions : GModulation G :=
  NT0318R4FixedPointModulation.modulation (⊥ : Subgroup G) C

def shift (g : G) {X : BSet G} (x : Vertices X) : Vertices X :=
  ⟨g • x.1,by intro r hr; rw [Subgroup.mem_bot.mp hr]; exact one_smul _ _⟩

@[simp] theorem shift_one {X : BSet G} (x : Vertices X) : shift (1 : G) x = x :=
  Subtype.ext (one_smul _ _)

@[simp] theorem shift_mul (g h : G) {X : BSet G} (x : Vertices X) :
    shift g (shift h x) = shift (g*h) x := Subtype.ext (mul_smul _ _ _).symm

@[simp] theorem fixedMap_shift (g : G) {X Y : BSet G} (f : X ⟶ Y)
    (x : Vertices X) :
    fixedMap (⊥ : Subgroup G) f (shift g x) =
      shift g (fixedMap (⊥ : Subgroup G) f x) := Subtype.ext (f.2 _ _)

theorem shift_injective (g : G) {X : BSet G} :
    Function.Injective (shift g : Vertices X → Vertices X) := by
  intro a b hab
  have hh := congrArg (shift g⁻¹) hab
  simpa only [shift_mul,inv_mul_cancel,shift_one] using hh

noncomputable def rotate (g : G) (X : BSet G) :
    (functions C).obj X →+ (functions C).obj X where
  toFun a x := a (shift g x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem push_rotate (g : G) {X Y : BSet G} (f : X ⟶ Y)
    (a : (functions C).obj X) (y : Vertices Y) :
    (functions C).push f (rotate C g X a) y =
      (functions C).push f a (shift g y) := by
  classical
  change (∑ x ∈ Finset.univ.filter
    (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y), a (shift g x)) =
    ∑ x ∈ Finset.univ.filter
      (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = shift g y), a x
  apply Finset.sum_bij (fun x _ => shift g x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [fixedMap_shift,(Finset.mem_filter.mp hx).2]⟩
  · intro x hx z hz he
    exact shift_injective g he
  · intro z hz
    refine ⟨shift g⁻¹ z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · rw [fixedMap_shift,(Finset.mem_filter.mp hz).2,shift_mul,inv_mul_cancel,shift_one]
    · simp only [shift_mul,mul_inv_cancel,shift_one]
  · intro x hx
    rfl

noncomputable def boundary (s t : G) :
    GModulationHom G (product (functions C) (functions C)) (functions C) where
  app X :=
    ((rotate C s X - AddMonoidHom.id _).comp (AddMonoidHom.fst _ _)) +
      ((rotate C t X - AddMonoidHom.id _).comp (AddMonoidHom.snd _ _))
  natural_pull f := by
    apply AddMonoidHom.ext
    intro a
    funext x
    change a.1 (fixedMap (⊥ : Subgroup G) f (shift s x)) -
      a.1 (fixedMap (⊥ : Subgroup G) f x) +
      (a.2 (fixedMap (⊥ : Subgroup G) f (shift t x)) -
        a.2 (fixedMap (⊥ : Subgroup G) f x)) =
      a.1 (shift s (fixedMap (⊥ : Subgroup G) f x)) -
      a.1 (fixedMap (⊥ : Subgroup G) f x) +
      (a.2 (shift t (fixedMap (⊥ : Subgroup G) f x)) -
        a.2 (fixedMap (⊥ : Subgroup G) f x))
    rw [fixedMap_shift,fixedMap_shift]
  natural_push f := by
    apply AddMonoidHom.ext
    intro a
    funext y
    change (functions C).push f a.1 (shift s y) - (functions C).push f a.1 y +
      ((functions C).push f a.2 (shift t y) - (functions C).push f a.2 y) =
      (functions C).push f (rotate C s _ a.1 - a.1 + (rotate C t _ a.2 - a.2)) y
    rw [map_add,map_sub,map_sub]
    change _ = (functions C).push f (rotate C s _ a.1) y -
      (functions C).push f a.1 y + ((functions C).push f (rotate C t _ a.2) y -
        (functions C).push f a.2 y)
    rw [push_rotate,push_rotate]

noncomputable def modulation (s t : G) : GModulation G :=
  NT0318R4KernelModulation.modulation (boundary C s t)

theorem functions_pull_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Function.Injective ((functions C).pull f) := by
  intro a b hab
  funext y
  obtain ⟨x,hx⟩ := hf y.1
  let z : Vertices X := ⟨x,by intro r hr; rw [Subgroup.mem_bot.mp hr]; exact one_smul _ _⟩
  have hz : fixedMap (⊥ : Subgroup G) f z = y := Subtype.ext hx
  have hh := congrFun hab z
  change a (fixedMap (⊥ : Subgroup G) f z) = b (fixedMap (⊥ : Subgroup G) f z) at hh
  rwa [hz] at hh

theorem pull_injective (s t : G) {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Function.Injective ((modulation C s t).pull f) := by
  apply NT0318R4KernelModulation.pull_injective
  intro a b hab
  exact Prod.ext
    (functions_pull_injective C f hf (congrArg Prod.fst hab))
    (functions_pull_injective C f hf (congrArg Prod.snd hab))

end NT0318R4GraphCycles

end NT0319Inline7


/- Inlined from .workspace/tmp/NT0318R5GraphAlgebra.lean, preserving source attribution. -/
section NT0319Inline8
set_option maxHeartbeats 1000000

/-! NT0318 round 5 integral graph algebra. The round 4 fiber and graph
lemmas are reused with their original namespaces and attribution. -/



/-! Finite permutation-fiber exactness used to test the cyclic axioms. -/
namespace NT0318R4FiberExactness
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I J C : Type*} [Fintype I] [Fintype J] [AddCommGroup C]

noncomputable def single (x : I) (c : C) : I → C := Pi.single x c

noncomputable def difference (e : Equiv.Perm I) : (I → C) →+ (I → C) where
  toFun b x := b (e x) - b x
  map_zero' := by funext x; simp
  map_add' b c := by funext x; simp only [Pi.add_apply]; abel

theorem single_difference_mem (e : Equiv.Perm I) (x : I) (c : C) :
    single x c - single (e x) c ∈ (difference (C := C) e).range := by
  classical
  refine ⟨single (e x) c, ?_⟩
  funext z
  change single (e x) c (e z) - single (e x) c z =
    single x c z - single (e x) c z
  congr 1
  by_cases h : x = z
  · subst z; simp [single]
  · have he : e x ≠ e z := fun hh => h (e.injective hh)
    simp [single, Pi.single_apply, h, he]

theorem single_pow_difference_mem (e : Equiv.Perm I) (x : I) (c : C) (n : ℕ) :
    single x c - single ((e ^ n) x) c ∈ (difference (C := C) e).range := by
  classical
  induction n with
  | zero => simpa using (difference (C := C) e).range.zero_mem
  | succ n ih =>
    have hh := (difference (C := C) e).range.add_mem ih
      (single_difference_mem e ((e ^ n) x) c)
    convert hh using 1 <;> simp [pow_succ', Equiv.Perm.mul_apply] <;> abel

theorem zero_fiber_sum_mem_difference
    (q : I → J) (hq : Function.Surjective q) (e : Equiv.Perm I)
    (htrans : ∀ x y : I, q x = q y → ∃ n : ℕ, (e ^ n) x = y)
    (a : I → C)
    (ha : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => q x = y), a x = 0) :
    a ∈ (difference (C := C) e).range := by
  classical
  let s : J → I := Function.surjInv hq
  have hs : ∀ y, q (s y) = y := Function.surjInv_eq hq
  have hsingle : ∀ x, single x (a x) - single (s (q x)) (a x) ∈
      (difference (C := C) e).range := by
    intro x
    obtain ⟨n,hn⟩ := htrans x (s (q x)) (hs (q x)).symm
    simpa only [hn] using single_pow_difference_mem e x (a x) n
  have hsum : (∑ x : I, (single x (a x) - single (s (q x)) (a x))) ∈
      (difference (C := C) e).range := AddSubgroup.sum_mem _ (fun x _ => hsingle x)
  have hdiag : (∑ x : I, single x (a x)) = a := by
    funext x
    simp [single, Pi.single_apply, Finset.sum_ite_eq]
  have hbase : (∑ x : I, single (s (q x)) (a x)) = 0 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset I) q]
    apply Finset.sum_eq_zero
    intro y _
    calc
      (∑ x ∈ Finset.univ.filter (fun x => q x = y), single (s (q x)) (a x)) =
          ∑ x ∈ Finset.univ.filter (fun x => q x = y), single (s y) (a x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = single (s y) (∑ x ∈ Finset.univ.filter (fun x => q x = y), a x) :=
        (map_sum (AddMonoidHom.single (fun _ : I => C) (s y)) _ _).symm
      _ = 0 := by rw [ha]; simp [single]
  simpa only [Finset.sum_sub_distrib, hdiag, hbase, sub_zero] using hsum

theorem invariant_descends
    (q : I → J) (hq : Function.Surjective q) (e : Equiv.Perm I)
    (htrans : ∀ x y : I, q x = q y → ∃ n : ℕ, (e ^ n) x = y)
    (a : I → C) (ha : ∀ x, a (e x) = a x) :
    ∃ b : J → C, ∀ x, b (q x) = a x := by
  classical
  let s : J → I := Function.surjInv hq
  have hs : ∀ y, q (s y) = y := Function.surjInv_eq hq
  have hpow : ∀ n : ℕ, ∀ x, a ((e ^ n) x) = a x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ha, ih]
  refine ⟨fun y => a (s y),?_⟩
  intro x
  obtain ⟨n,hn⟩ := htrans x (s (q x)) (hs (q x)).symm
  change a (s (q x)) = a x
  rw [← hn, hpow]

end NT0318R4FiberExactness


/-! Connected graph boundary algebra, independently of the proposed valued
model. The two permutations specify the two edge labels. -/
namespace NT0318R4GraphBoundary
open NT0318R4FiberExactness
open scoped BigOperators
universe u v
variable {V : Type u} {C : Type v} [Fintype V] [AddCommGroup C]

noncomputable def boundary (s t : Equiv.Perm V) : ((V → C) × (V → C)) →+ (V → C) :=
  (difference s).comp (AddMonoidHom.fst _ _) +
    (difference t).comp (AddMonoidHom.snd _ _)

theorem first_difference_mem (s t : Equiv.Perm V) (x : V) (c : C) :
    single x c - single (s x) c ∈ (boundary (C := C) s t).range := by
  obtain ⟨a,ha⟩ := single_difference_mem s x c
  refine ⟨(a,0),?_⟩
  change difference s a + difference t 0 = _
  rw [map_zero,add_zero,ha]

theorem second_difference_mem (s t : Equiv.Perm V) (x : V) (c : C) :
    single x c - single (t x) c ∈ (boundary (C := C) s t).range := by
  obtain ⟨a,ha⟩ := single_difference_mem t x c
  refine ⟨(0,a),?_⟩
  change difference s 0 + difference t a = _
  rw [map_zero,zero_add,ha]

def accessible (s t : Equiv.Perm V) : Subgroup (Equiv.Perm V) where
  carrier := {g | ∀ x : V, ∀ c : C,
    single x c - single (g x) c ∈ (boundary (C := C) s t).range}
  one_mem' := by intro x c; simpa using (boundary (C := C) s t).range.zero_mem
  mul_mem' := by
    intro g h hg hh x c
    have hm := (boundary (C := C) s t).range.add_mem (hh x c) (hg (h x) c)
    convert hm using 1 <;> simp only [Equiv.Perm.mul_apply] <;> abel
  inv_mem' := by
    intro g hg x c
    have hm := (boundary (C := C) s t).range.neg_mem (hg (g⁻¹ x) c)
    convert hm using 1 <;>
      simp only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] <;> abel

theorem generators_accessible (s t : Equiv.Perm V) :
    Subgroup.closure ({s,t} : Set (Equiv.Perm V)) ≤ accessible (C := C) s t := by
  apply (Subgroup.closure_le (accessible (C := C) s t)).mpr
  intro g hg
  rcases Set.mem_insert_iff.mp hg with he | ht
  · subst g
    change ∀ x : V, ∀ c : C, single x c - single (s x) c ∈
      (boundary (C := C) s t).range
    exact first_difference_mem s t
  · have he : g = t := Set.mem_singleton_iff.mp ht
    subst g
    change ∀ x : V, ∀ c : C, single x c - single (t x) c ∈
      (boundary (C := C) s t).range
    exact second_difference_mem s t

theorem boundary_sum_zero (s t : Equiv.Perm V) (a : (V → C) × (V → C)) :
    ∑ x : V, boundary s t a x = 0 := by
  change (∑ x : V, (a.1 (s x) - a.1 x + (a.2 (t x) - a.2 x))) = 0
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp s a.1,Equiv.sum_comp t a.2]
  abel

theorem zero_sum_mem_boundary (s t : Equiv.Perm V) [Nonempty V]
    (hconn : ∀ x y : V, ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm V)), g x = y)
    (a : V → C) (ha : ∑ x : V, a x = 0) : a ∈ (boundary (C := C) s t).range := by
  classical
  let y : V := Classical.choice inferInstance
  have hh : ∀ x : V, single x (a x) - single y (a x) ∈ (boundary (C := C) s t).range := by
    intro x
    obtain ⟨g,hg,hxy⟩ := hconn x y
    simpa only [hxy] using generators_accessible s t hg x (a x)
  have hm : (∑ x : V, (single x (a x) - single y (a x))) ∈
      (boundary (C := C) s t).range :=
    AddSubgroup.sum_mem _ (fun x _ => hh x)
  have hdiag : (∑ x : V, single x (a x)) = a := by
    funext x
    simp [single,Pi.single_apply,Finset.sum_ite_eq]
  have hbase : (∑ x : V, single y (a x)) = 0 := by
    change (∑ x : V, AddMonoidHom.single (fun _ : V => C) y (a x)) = 0
    rw [← map_sum,ha,map_zero]
  simpa only [Finset.sum_sub_distrib,hdiag,hbase,sub_zero] using hm

theorem mem_boundary_iff_sum_zero (s t : Equiv.Perm V) [Nonempty V]
    (hconn : ∀ x y : V, ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm V)), g x = y)
    (a : V → C) : a ∈ (boundary (C := C) s t).range ↔ ∑ x : V, a x = 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    exact boundary_sum_zero s t b
  · exact zero_sum_mem_boundary s t hconn a

end NT0318R4GraphBoundary


/-! Integral graph cycles have the expected cyclic transfer kernel.
Uniform fiber size and graph connectedness are explicit assumptions. -/
namespace NT0318R4GraphCyclicKernel
open NT0318R4FiberExactness NT0318R4GraphBoundary
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u
variable {I J : Type u} [Fintype I] [Fintype J]

noncomputable def fiberPush (q : I → J) : (I → ℤ) →+ (J → ℤ) where
  toFun a y := ∑ x ∈ Finset.univ.filter (fun x => q x = y), a x
  map_zero' := by funext y; simp
  map_add' a b := by funext y; simp only [Pi.add_apply,Finset.sum_add_distrib]

@[simp] theorem fiberPush_apply (q : I → J) (a : I → ℤ) (y : J) :
    fiberPush q a y =
      ∑ x ∈ Finset.univ.filter (fun x => q x = y), a x := rfl

theorem sum_pull (q : I → J) (n : ℕ)
    (hn : ∀ y : J, (Finset.univ.filter (fun x : I => q x = y)).card = n)
    (b : J → ℤ) : (∑ x : I, b (q x)) = n • ∑ y : J, b y := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset I) q]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ Finset.univ.filter (fun x : I => q x = y), b (q x)) =
      ∑ x ∈ Finset.univ.filter (fun x : I => q x = y), b y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
    _ = n • b y := by rw [Finset.sum_const,hn]

theorem boundary_pull (q : I → J) (s t : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (c : (J → ℤ) × (J → ℤ)) :
    boundary s t ((fun x => c.1 (q x)),(fun x => c.2 (q x))) =
      fun x => boundary s' t' c (q x) := by
  funext x
  change c.1 (q (s x)) - c.1 (q x) + (c.2 (q (t x)) - c.2 (q x)) = _
  rw [hs,ht]
  rfl

theorem boundary_difference (s t e : Equiv.Perm I)
    (hs : ∀ x, e (s x) = s (e x)) (ht : ∀ x, e (t x) = t (e x))
    (c : (I → ℤ) × (I → ℤ)) :
    boundary s t (difference e c.1,difference e c.2) =
      difference e (boundary s t c) := by
  funext x
  change (c.1 (e (s x)) - c.1 (s x) - (c.1 (e x) - c.1 x) +
    (c.2 (e (t x)) - c.2 (t x) - (c.2 (e x) - c.2 x))) =
    (c.1 (s (e x)) - c.1 (e x) + (c.2 (t (e x)) - c.2 (e x)) -
      (c.1 (s x) - c.1 x + (c.2 (t x) - c.2 x)))
  rw [hs,ht]
  abel

theorem cyclic_kernel_lift [Nonempty J]
    (q : I → J) (hq : Function.Surjective q)
    (s t e : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (hse : ∀ x, e (s x) = s (e x)) (hte : ∀ x, e (t x) = t (e x))
    (hqe : ∀ x, q (e x) = q x)
    (htrans : ∀ x y : I, q x = q y → ∃ k : ℕ, (e^k) x = y)
    (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : J, (Finset.univ.filter (fun x : I => q x = y)).card = n)
    (hconn : ∀ x y : J, ∃ g ∈ Subgroup.closure ({s',t'} : Set (Equiv.Perm J)), g x = y)
    (a : (I → ℤ) × (I → ℤ))
    (ha : boundary s t a = 0)
    (hpush : fiberPush q a.1 = 0 ∧ fiberPush q a.2 = 0) :
    ∃ c : (I → ℤ) × (I → ℤ), boundary s t c = 0 ∧
      difference e c.1 = a.1 ∧ difference e c.2 = a.2 := by
  classical
  obtain ⟨c₁,hc₁⟩ := zero_fiber_sum_mem_difference q hq e htrans a.1
    (fun y => congrFun hpush.1 y)
  obtain ⟨c₂,hc₂⟩ := zero_fiber_sum_mem_difference q hq e htrans a.2
    (fun y => congrFun hpush.2 y)
  let c : (I → ℤ) × (I → ℤ) := (c₁,c₂)
  have hdiff : difference e (boundary s t c) = 0 := by
    rw [← boundary_difference s t e hse hte c]
    change boundary s t (difference e c₁,difference e c₂) = 0
    rw [hc₁,hc₂]
    exact ha
  have hinv : ∀ x, boundary s t c (e x) = boundary s t c x := by
    intro x
    exact sub_eq_zero.mp (congrFun hdiff x)
  obtain ⟨b,hb⟩ := invariant_descends q hq e htrans (boundary s t c) hinv
  have hsum : n • ∑ y : J, b y = 0 := by
    rw [← sum_pull q n hcard b]
    have heq : (fun x => b (q x)) = boundary s t c := funext hb
    rw [heq]
    exact boundary_sum_zero s t c
  have hbzero : (∑ y : J, b y) = 0 := by
    rw [nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  obtain ⟨d,hd⟩ := zero_sum_mem_boundary s' t' hconn b hbzero
  let pd : (I → ℤ) × (I → ℤ) := ((fun x => d.1 (q x)),(fun x => d.2 (q x)))
  have hpd : boundary s t pd = boundary s t c := by
    rw [boundary_pull q s t s' t' hs ht d,hd]
    exact funext hb
  refine ⟨c-pd,?_,?_,?_⟩
  · rw [map_sub,hpd,sub_self]
  · change difference e (c₁-(fun x => d.1 (q x))) = a.1
    rw [map_sub,hc₁]
    have hz : difference e (fun x => d.1 (q x)) = 0 := by
      funext x
      change d.1 (q (e x))-d.1 (q x) = 0
      rw [hqe,sub_self]
    rw [hz,sub_zero]
  · change difference e (c₂-(fun x => d.2 (q x))) = a.2
    rw [map_sub,hc₂]
    have hz : difference e (fun x => d.2 (q x)) = 0 := by
      funext x
      change d.2 (q (e x))-d.2 (q x) = 0
      rw [hqe,sub_self]
    rw [hz,sub_zero]

end NT0318R4GraphCyclicKernel


/-! NT0318 round 5: an explicit integral obstruction for cyclic graph covers.
This is new proof-only work. It does not assume the benchmark conclusion. -/
namespace NT0318R5Snake

variable {C₁ C₀ D₁ D₀ : Type*}
  [AddCommGroup C₁] [AddCommGroup C₀] [AddCommGroup D₁] [AddCommGroup D₀]

structure CyclicDiagram (C₁ C₀ D₁ D₀ : Type*)
    [AddCommGroup C₁] [AddCommGroup C₀] [AddCommGroup D₁] [AddCommGroup D₀] where
  degree : ℕ
  degree_pos : 0 < degree
  boundary : C₁ →+ C₀
  baseBoundary : D₁ →+ D₀
  pushEdge : C₁ →+ D₁
  pushVertex : C₀ →+ D₀
  deltaEdge : C₁ →+ C₁
  deltaVertex : C₀ →+ C₀
  pullVertex : D₀ →+ C₀
  sumVertex : C₀ →+ ℤ
  sumBaseVertex : D₀ →+ ℤ
  pushEdge_surjective : Function.Surjective pushEdge
  deltaEdge_range : deltaEdge.range = pushEdge.ker
  deltaVertex_range : deltaVertex.range = pushVertex.ker
  pullVertex_range : pullVertex.range = deltaVertex.ker
  boundary_delta (a : C₁) : boundary (deltaEdge a) = deltaVertex (boundary a)
  boundary_push (a : C₁) : baseBoundary (pushEdge a) = pushVertex (boundary a)
  boundary_range : boundary.range = sumVertex.ker
  sum_delta (a : C₀) : sumVertex (deltaVertex a) = 0
  sum_pull (a : D₀) : sumVertex (pullVertex a) = (degree : ℤ) * sumBaseVertex a
  sum_surjective : Function.Surjective sumVertex
  sumBase_surjective : Function.Surjective sumBaseVertex

namespace CyclicDiagram

variable (S : CyclicDiagram C₁ C₀ D₁ D₀)

abbrev Cycle := S.boundary.ker
abbrev BaseCycle := S.baseBoundary.ker

def relation : AddSubgroup (C₁ × C₀) :=
  ((S.boundary.comp (AddMonoidHom.fst _ _)) -
    (S.deltaVertex.comp (AddMonoidHom.snd _ _))).ker

@[simp] theorem relation_iff (a : C₁ × C₀) :
    a ∈ S.relation ↔ S.boundary a.1 = S.deltaVertex a.2 := by
  change S.boundary a.1 - S.deltaVertex a.2 = 0 ↔ _
  exact sub_eq_zero

theorem push_delta_zero (a : C₁) : S.pushEdge (S.deltaEdge a) = 0 := by
  have h : S.deltaEdge a ∈ S.deltaEdge.range := ⟨a,rfl⟩
  rw [S.deltaEdge_range] at h
  exact h

theorem vertex_push_delta_zero (a : C₀) : S.pushVertex (S.deltaVertex a) = 0 := by
  have h : S.deltaVertex a ∈ S.deltaVertex.range := ⟨a,rfl⟩
  rw [S.deltaVertex_range] at h
  exact h

theorem delta_pull_zero (a : D₀) : S.deltaVertex (S.pullVertex a) = 0 := by
  have h : S.pullVertex a ∈ S.pullVertex.range := ⟨a,rfl⟩
  rw [S.pullVertex_range] at h
  exact h

theorem sum_boundary_zero (a : C₁) : S.sumVertex (S.boundary a) = 0 := by
  have h : S.boundary a ∈ S.boundary.range := ⟨a,rfl⟩
  rw [S.boundary_range] at h
  exact h

def toBase : S.relation →+ S.BaseCycle where
  toFun z := ⟨S.pushEdge z.1.1,by
    change S.baseBoundary (S.pushEdge z.1.1) = 0
    rw [S.boundary_push,(S.relation_iff z.1).mp z.2,S.vertex_push_delta_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem toBase_surjective : Function.Surjective S.toBase := by
  intro b
  obtain ⟨a,ha⟩ := S.pushEdge_surjective b.1
  have hz : S.boundary a ∈ S.pushVertex.ker := by
    change S.pushVertex (S.boundary a) = 0
    rw [← S.boundary_push,ha]
    exact b.2
  rw [← S.deltaVertex_range] at hz
  obtain ⟨c,hc⟩ := hz
  refine ⟨⟨(a,c),(S.relation_iff _).mpr hc.symm⟩,?_⟩
  exact Subtype.ext ha

def relationObstruction : S.relation →+ ZMod S.degree :=
  ((Int.castRingHom (ZMod S.degree)).toAddMonoidHom.comp S.sumVertex).comp
    ((AddMonoidHom.snd C₁ C₀).comp S.relation.subtype)

@[simp] theorem relationObstruction_apply (z : S.relation) :
    S.relationObstruction z = (S.sumVertex z.1.2 : ZMod S.degree) := rfl

theorem relationObstruction_kills_kernel : S.toBase.ker ≤ S.relationObstruction.ker := by
  intro z hz
  have hpa : S.pushEdge z.1.1 = 0 := congrArg Subtype.val hz
  have hm : z.1.1 ∈ S.deltaEdge.range := by
    rw [S.deltaEdge_range]
    exact hpa
  obtain ⟨a,ha⟩ := hm
  have ht : S.deltaVertex (z.1.2 - S.boundary a) = 0 := by
    rw [map_sub,← S.boundary_delta,ha,
      ← (S.relation_iff z.1).mp z.2,sub_self]
  have hi : z.1.2 - S.boundary a ∈ S.pullVertex.range := by
    rw [S.pullVertex_range]
    exact ht
  obtain ⟨b,hb⟩ := hi
  have hs : S.sumVertex z.1.2 = (S.degree : ℤ) * S.sumBaseVertex b := by
    have hh := congrArg S.sumVertex hb
    rw [S.sum_pull,map_sub,S.sum_boundary_zero,sub_zero] at hh
    exact hh.symm
  change (S.sumVertex z.1.2 : ZMod S.degree) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨S.sumBaseVertex b,hs⟩

noncomputable def obstruction : S.BaseCycle →+ ZMod S.degree :=
  S.toBase.liftOfSurjective S.toBase_surjective
    ⟨S.relationObstruction,S.relationObstruction_kills_kernel⟩

@[simp] theorem obstruction_toBase (z : S.relation) :
    S.obstruction (S.toBase z) = S.relationObstruction z := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

def norm : S.Cycle →+ S.BaseCycle where
  toFun a := ⟨S.pushEdge a.1,by
    change S.baseBoundary (S.pushEdge a.1) = 0
    rw [S.boundary_push,a.2,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem norm_range : S.norm.range = S.obstruction.ker := by
  apply le_antisymm
  · rintro b ⟨a,rfl⟩
    let z : S.relation := ⟨(a.1,0),(S.relation_iff _).mpr (by rw [a.2,map_zero])⟩
    have he : S.toBase z = S.norm a := rfl
    change S.obstruction (S.norm a) = 0
    rw [← he,S.obstruction_toBase]
    change (S.sumVertex 0 : ZMod S.degree) = 0
    rw [map_zero,Int.cast_zero]
  · intro b hb
    obtain ⟨z,hz⟩ := S.toBase_surjective b
    have hd : (S.degree : ℤ) ∣ S.sumVertex z.1.2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have he := S.obstruction_toBase z
      rw [hz] at he
      exact he.symm.trans hb
    obtain ⟨k,hk⟩ := hd
    obtain ⟨d,hd⟩ := S.sumBase_surjective k
    have hs : S.sumVertex (z.1.2 - S.pullVertex d) = 0 := by
      rw [map_sub,S.sum_pull,hd,hk,sub_self]
    have hm : z.1.2 - S.pullVertex d ∈ S.boundary.range := by
      rw [S.boundary_range]
      exact hs
    obtain ⟨a,ha⟩ := hm
    have hcyc : S.boundary (z.1.1 - S.deltaEdge a) = 0 := by
      rw [map_sub,S.boundary_delta,(S.relation_iff z.1).mp z.2,ha,
        map_sub,S.delta_pull_zero,sub_zero,sub_self]
    refine ⟨⟨z.1.1-S.deltaEdge a,hcyc⟩,?_⟩
    apply Subtype.ext
    change S.pushEdge (z.1.1-S.deltaEdge a) = b.1
    rw [map_sub,S.push_delta_zero,sub_zero]
    exact congrArg Subtype.val hz

theorem obstruction_surjective : Function.Surjective S.obstruction := by
  intro b
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective b
  obtain ⟨c,hc⟩ := S.sum_surjective m
  have hz : S.deltaVertex c ∈ S.boundary.range := by
    rw [S.boundary_range]
    exact S.sum_delta c
  obtain ⟨a,ha⟩ := hz
  let z : S.relation := ⟨(a,c),(S.relation_iff _).mpr ha⟩
  refine ⟨S.toBase z,?_⟩
  rw [S.obstruction_toBase]
  change (S.sumVertex c : ZMod S.degree) = b
  rw [hc,hm]

noncomputable def normQuotientEquiv :
    (S.BaseCycle ⧸ S.norm.range) ≃+ ZMod S.degree := by
  rw [S.norm_range]
  exact QuotientAddGroup.quotientKerEquivOfSurjective S.obstruction S.obstruction_surjective

theorem norm_index : S.norm.range.index = S.degree := by
  change Nat.card (S.BaseCycle ⧸ S.norm.range) = S.degree
  rw [Nat.card_congr S.normQuotientEquiv.toEquiv]
  letI : NeZero S.degree := ⟨S.degree_pos.ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]


end CyclicDiagram
end NT0318R5Snake

/-! New round 5: the graph diagram realizes the integral obstruction above. -/
namespace NT0318R5GraphCyclicIndex
open NT0318R4FiberExactness NT0318R4GraphBoundary NT0318R4GraphCyclicKernel
open NT0318R5Snake
open scoped BigOperators
universe u
variable {I J : Type u} [Fintype I] [Fintype J]
attribute [local instance] Classical.propDecidable

noncomputable def fiberPull (q : I → J) : (J → ℤ) →+ (I → ℤ) where
  toFun b := fun x => b (q x)
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def total (I : Type u) [Fintype I] : (I → ℤ) →+ ℤ where
  toFun a := ∑ x, a x
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

theorem total_surjective [Nonempty I] : Function.Surjective (total I) := by
  classical
  intro n
  let x : I := Classical.choice inferInstance
  refine ⟨Pi.single x n,?_⟩
  change (∑ y : I, Pi.single x n y) = n
  simp

theorem fiberPush_single (q : I → J) (x : I) (n : ℤ) :
    fiberPush q (Pi.single x n) = Pi.single (q x) n := by
  classical
  funext y
  change (∑ z ∈ Finset.univ.filter (fun z => q z = y), Pi.single x n z) = _
  by_cases h : q x = y
  · subst y
    simp [Pi.single_apply]
  · simp [Pi.single_apply,h]

theorem fiberPush_surjective (q : I → J) (hq : Function.Surjective q) :
    Function.Surjective (fiberPush q) := by
  classical
  intro b
  let s := Function.surjInv hq
  have hs := Function.surjInv_eq hq
  refine ⟨∑ y : J, Pi.single (s y) (b y),?_⟩
  rw [map_sum]
  simp only [fiberPush_single]
  have hs' : ∀ y, q (s y) = y := hs
  simp only [hs']
  funext y
  simp [Pi.single_apply,Finset.sum_ite_eq]

theorem fiberPush_rotate (q : I → J) (e : Equiv.Perm I) (e' : Equiv.Perm J)
    (he : ∀ x, q (e x) = e' (q x)) (a : I → ℤ) (y : J) :
    fiberPush q (fun x => a (e x)) y = fiberPush q a (e' y) := by
  classical
  change (∑ x ∈ Finset.univ.filter (fun x => q x = y), a (e x)) =
    ∑ x ∈ Finset.univ.filter (fun x => q x = e' y), a x
  apply Finset.sum_bij (fun x _ => e x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [he,(Finset.mem_filter.mp hx).2]⟩
  · intro x hx z hz hh
    exact e.injective hh
  · intro z hz
    refine ⟨e.symm z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
    apply e'.injective
    rw [← he,Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hz).2
  · intro x hx
    rfl

theorem fiberPush_difference (q : I → J) (e : Equiv.Perm I) (e' : Equiv.Perm J)
    (he : ∀ x, q (e x) = e' (q x)) (a : I → ℤ) :
    fiberPush q (difference e a) = difference e' (fiberPush q a) := by
  funext y
  change fiberPush q ((fun x => a (e x))-a) y = _
  rw [map_sub]
  change fiberPush q (fun x => a (e x)) y - fiberPush q a y = _
  rw [fiberPush_rotate q e e' he]
  rfl

theorem fiberPush_delta_zero (q : I → J) (e : Equiv.Perm I)
    (he : ∀ x, q (e x) = q x) (a : I → ℤ) :
    fiberPush q (difference e a) = 0 := by
  rw [fiberPush_difference q e (Equiv.refl _) he]
  ext y
  exact sub_self _

theorem delta_range (q : I → J) (hq : Function.Surjective q)
    (e : Equiv.Perm I) (he : ∀ x, q (e x) = q x)
    (htrans : ∀ x y : I, q x = q y → ∃ k : ℕ, (e^k) x = y) :
    (difference (C := ℤ) e).range = (fiberPush q).ker := by
  apply le_antisymm
  · rintro a ⟨b,rfl⟩
    exact fiberPush_delta_zero q e he b
  · intro a ha
    exact zero_fiber_sum_mem_difference q hq e htrans a (fun y => congrFun ha y)

theorem pull_range (q : I → J) (hq : Function.Surjective q)
    (e : Equiv.Perm I) (he : ∀ x, q (e x) = q x)
    (htrans : ∀ x y : I, q x = q y → ∃ k : ℕ, (e^k) x = y) :
    (fiberPull q).range = (difference (C := ℤ) e).ker := by
  apply le_antisymm
  · rintro a ⟨b,rfl⟩
    ext x
    change b (q (e x)) - b (q x) = 0
    rw [he,sub_self]
  · intro a ha
    obtain ⟨b,hb⟩ := invariant_descends q hq e htrans a
      (fun x => sub_eq_zero.mp (congrFun ha x))
    exact ⟨b,funext hb⟩

theorem boundary_push (q : I → J) (s t : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (a : (I → ℤ) × (I → ℤ)) :
    boundary s' t' (fiberPush q a.1,fiberPush q a.2) =
      fiberPush q (boundary s t a) := by
  change difference s' (fiberPush q a.1) + difference t' (fiberPush q a.2) =
    fiberPush q (difference s a.1 + difference t a.2)
  rw [map_add,fiberPush_difference q s s' hs,fiberPush_difference q t t' ht]

noncomputable def pairMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : (A × A) →+ (B × B) where
  toFun a := (f a.1,f a.2)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem pairMap_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : Function.Surjective (pairMap f) := by
  rintro ⟨b₁,b₂⟩
  obtain ⟨a₁,ha₁⟩ := hf b₁
  obtain ⟨a₂,ha₂⟩ := hf b₂
  exact ⟨(a₁,a₂),Prod.ext ha₁ ha₂⟩

theorem pairMap_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ A) (g : A →+ B) (hfg : f.range = g.ker) :
    (pairMap f).range = (pairMap g).ker := by
  apply le_antisymm
  · rintro b ⟨a,rfl⟩
    have h₁ := hfg.le (show f a.1 ∈ f.range from ⟨a.1,rfl⟩)
    have h₂ := hfg.le (show f a.2 ∈ f.range from ⟨a.2,rfl⟩)
    exact Prod.ext h₁ h₂
  · intro b hb
    have h₁ : b.1 ∈ f.range := by
      rw [hfg]
      exact congrArg Prod.fst hb
    have h₂ : b.2 ∈ f.range := by
      rw [hfg]
      exact congrArg Prod.snd hb
    obtain ⟨a₁,ha₁⟩ := h₁
    obtain ⟨a₂,ha₂⟩ := h₂
    exact ⟨(a₁,a₂),Prod.ext ha₁ ha₂⟩

noncomputable def graphDiagram [Nonempty I] [Nonempty J]
    (q : I → J) (hq : Function.Surjective q)
    (s t e : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (hse : ∀ x, e (s x) = s (e x)) (hte : ∀ x, e (t x) = t (e x))
    (hqe : ∀ x, q (e x) = q x)
    (htrans : ∀ x y : I, q x = q y → ∃ k : ℕ, (e^k) x = y)
    (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : J, (Finset.univ.filter (fun x : I => q x = y)).card = n)
    (hconn : ∀ x y : I, ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y) :
    CyclicDiagram ((I → ℤ) × (I → ℤ)) (I → ℤ)
      ((J → ℤ) × (J → ℤ)) (J → ℤ) where
  degree := n
  degree_pos := hn
  boundary := boundary s t
  baseBoundary := boundary s' t'
  pushEdge := pairMap (fiberPush q)
  pushVertex := fiberPush q
  deltaEdge := pairMap (difference e)
  deltaVertex := difference e
  pullVertex := fiberPull q
  sumVertex := total I
  sumBaseVertex := total J
  pushEdge_surjective := pairMap_surjective _ (fiberPush_surjective q hq)
  deltaEdge_range := pairMap_range _ _ (delta_range q hq e hqe htrans)
  deltaVertex_range := delta_range q hq e hqe htrans
  pullVertex_range := pull_range q hq e hqe htrans
  boundary_delta := boundary_difference s t e hse hte
  boundary_push := boundary_push q s t s' t' hs ht
  boundary_range := by
    ext a
    exact mem_boundary_iff_sum_zero s t hconn a
  sum_delta a := by
    change (∑ x, (a (e x) - a x)) = 0
    rw [Finset.sum_sub_distrib,Equiv.sum_comp e a,sub_self]
  sum_pull a := by
    change (∑ x, a (q x)) = (n : ℤ) * ∑ y, a y
    rw [sum_pull q n hcard,nsmul_eq_mul]
  sum_surjective := total_surjective
  sumBase_surjective := total_surjective

noncomputable def graphNorm (q : I → J)
    (s t : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x)) :
    (boundary (C := ℤ) s t).ker →+ (boundary (C := ℤ) s' t').ker where
  toFun a := ⟨pairMap (fiberPush q) a.1,by
    change boundary s' t' (fiberPush q a.1.1,fiberPush q a.1.2) = 0
    rw [boundary_push q s t s' t' hs ht,a.2,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

@[simp] theorem graphNorm_val (q : I → J)
    (s t : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (a : (boundary (C := ℤ) s t).ker) :
    (graphNorm q s t s' t' hs ht a).1 = pairMap (fiberPush q) a.1 := rfl

theorem graphNorm_index [Nonempty I] [Nonempty J]
    (q : I → J) (hq : Function.Surjective q)
    (s t e : Equiv.Perm I) (s' t' : Equiv.Perm J)
    (hs : ∀ x, q (s x) = s' (q x)) (ht : ∀ x, q (t x) = t' (q x))
    (hse : ∀ x, e (s x) = s (e x)) (hte : ∀ x, e (t x) = t (e x))
    (hqe : ∀ x, q (e x) = q x)
    (htrans : ∀ x y : I, q x = q y → ∃ k : ℕ, (e^k) x = y)
    (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : J, (Finset.univ.filter (fun x : I => q x = y)).card = n)
    (hconn : ∀ x y : I, ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y) :
    (graphNorm q s t s' t' hs ht).range.index = n := by
  exact (graphDiagram q hq s t e s' t' hs ht hse hte hqe htrans n hn hcard hconn).norm_index

end NT0318R5GraphCyclicIndex

end NT0319Inline8


/- Inlined from .workspace/tmp/NT0318R5GraphHyp19.lean, preserving source attribution. -/
section NT0319Inline9

set_option maxHeartbeats 1000000

/-! The finite graph calculation is transported to the graph-cycle
modulation.  This file deliberately states topological two-generation as an
explicit hypothesis; a later layer supplies concrete generators. -/
namespace NT0318R5GraphHyp19

attribute [local instance] Classical.propDecidable

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0318R4FixedPointModulation NT0318R4GraphCycles
open NT0318R4FiberExactness NT0318R4GraphBoundary
open NT0318R4GraphCyclicKernel NT0318R5Snake NT0318R5GraphCyclicIndex

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

abbrev ZLift : Type u := ULift.{u} ℤ

noncomputable def zLiftEquiv : ZLift.{u} ≃+ ℤ where
  toFun x := x.down
  invFun x := ULift.up x
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def zLiftDown : ZLift.{u} →+ ℤ where
  toFun x := x.down
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem zLiftDown_apply (x : ZLift.{u}) : zLiftDown x = x.down := rfl

noncomputable def shiftEquiv (g : G) (X : BSet G) :
    Equiv.Perm (Vertices X) where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv x := by simp only [shift_mul, inv_mul_cancel, shift_one]
  right_inv x := by simp only [shift_mul, mul_inv_cancel, shift_one]

@[simp] theorem shiftEquiv_apply (g : G) (X : BSet G) (x : Vertices X) :
    shiftEquiv g X x = shift g x := rfl

theorem fixedMap_shiftEquiv (g : G) {X Y : BSet G} (f : X ⟶ Y)
    (x : Vertices X) :
    fixedMap (⊥ : Subgroup G) f (shiftEquiv g X x) =
      shiftEquiv g Y (fixedMap (⊥ : Subgroup G) f x) :=
  fixedMap_shift g f x

noncomputable def deckEquiv {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f)) : Equiv.Perm (Vertices X) where
  toFun := fixedMap (⊥ : Subgroup G) (deckMor G f e)
  invFun := fixedMap (⊥ : Subgroup G) (deckMor G f e⁻¹)
  left_inv x := by apply Subtype.ext; exact e.1.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact e.1.apply_symm_apply x.1

@[simp] theorem deckEquiv_apply {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f)) (x : Vertices X) :
    (deckEquiv f e x).1 = e.1 x.1 := rfl

theorem deckEquiv_shift_comm {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f)) (g : G) (x : Vertices X) :
    deckEquiv f e (shiftEquiv g X x) =
      shiftEquiv g X (deckEquiv f e x) := by
  apply Subtype.ext
  exact e.2.1 g x.1

noncomputable def cycleEquiv (s t : G) (X : BSet G) :
    (NT0318R4GraphCycles.modulation ZLift s t).obj X ≃+
      (NT0318R4GraphBoundary.boundary
        (C := ℤ) (shiftEquiv s X) (shiftEquiv t X)).ker where
  toFun a := ⟨((fun x => a.1.1 x |>.down), (fun x => a.1.2 x |>.down)), by
    funext x
    have ha := congrArg ULift.down (congrFun a.2 x)
    change (a.1.1 (shiftEquiv s X x)).down - (a.1.1 x).down +
      ((a.1.2 (shiftEquiv t X x)).down - (a.1.2 x).down) = 0
    exact ha⟩
  invFun a := ⟨((fun x => ULift.up (a.1.1 x)),
      (fun x => ULift.up (a.1.2 x))), by
    funext x
    apply ULift.ext
    exact congrFun a.2 x⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext <;> funext x
    · exact ULift.up_down _
    · exact ULift.up_down _
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem down_functions_push {X Y : BSet G} (f : X ⟶ Y)
    (a : Vertices X → ZLift) :
    (fun y => ((NT0318R4GraphCycles.functions ZLift).push f a y).down) =
      NT0318R4GraphCyclicKernel.fiberPush
        (fixedMap (⊥ : Subgroup G) f) (fun x => (a x).down) := by
  funext y
  change ((NT0318R4FixedPointModulation.push (⊥ : Subgroup G) ZLift f a) y).down = _
  rw [NT0318R4FixedPointModulation.push_apply]
  rw [NT0318R4GraphCyclicKernel.fiberPush_apply]
  convert
    (map_sum zLiftDown a
      (Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y))) using 1 <;>
    simp only [zLiftDown_apply]
  apply Finset.sum_congr
  · ext x
    simp
  · intro x hx
    rfl

theorem cycleEquiv_push (s t : G) {X Y : BSet G} (f : X ⟶ Y)
    (a : (NT0318R4GraphCycles.modulation ZLift s t).obj X) :
    (cycleEquiv s t Y
      ((NT0318R4GraphCycles.modulation ZLift s t).push f a)).1 =
      NT0318R5GraphCyclicIndex.pairMap
        (NT0318R4GraphCyclicKernel.fiberPush
          (fixedMap (⊥ : Subgroup G) f)) (cycleEquiv s t X a).1 := by
  apply Prod.ext
  · exact down_functions_push f a.1.1
  · exact down_functions_push f a.1.2

theorem cycleEquiv_deckDifference (s t : G) {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f))
    (a : (NT0318R4GraphCycles.modulation ZLift s t).obj X) :
    (cycleEquiv s t X
      (((NT0318R4GraphCycles.modulation ZLift s t).pull (deckMor G f e) a) - a)).1 =
      NT0318R5GraphCyclicIndex.pairMap
        (NT0318R4FiberExactness.difference (C := ℤ) (deckEquiv f e))
        (cycleEquiv s t X a).1 := by
  rfl

theorem range_map_of_square {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (a : A ≃+ C) (b : B ≃+ D) (f : A →+ B) (g : C →+ D)
    (h : ∀ x, b (f x) = g (a x)) :
    f.range.map b.toAddMonoidHom = g.range := by
  ext z
  constructor
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨a x,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨f (a.symm x),⟨a.symm x,rfl⟩,?_⟩
    change b (f (a.symm x)) = g x
    rw [h,a.apply_symm_apply]

theorem graph_cover_index (s t : G) {X Y : BSet G} [Nonempty (Vertices X)]
    [Nonempty (Vertices Y)] (f : X ⟶ Y) (e : ↥(deck G f))
    (hq : Function.Surjective (fixedMap (⊥ : Subgroup G) f))
    (htrans : ∀ x y : Vertices X,
      fixedMap (⊥ : Subgroup G) f x = fixedMap (⊥ : Subgroup G) f y →
      ∃ k : ℕ, (deckEquiv f e ^ k) x = y)
    (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : Vertices Y,
      (Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card = n)
    (hconn : ∀ x y : Vertices X,
      ∃ g ∈ Subgroup.closure
        ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))), g x = y) :
    ((NT0318R4GraphCycles.modulation ZLift s t).push f).range.index = n := by
  let N := graphNorm (fixedMap (⊥ : Subgroup G) f)
    (shiftEquiv s X) (shiftEquiv t X)
    (shiftEquiv s Y) (shiftEquiv t Y)
    (fixedMap_shiftEquiv s f) (fixedMap_shiftEquiv t f)
  have hnorm : ∀ a, cycleEquiv s t Y
      ((NT0318R4GraphCycles.modulation ZLift s t).push f a) =
      N (cycleEquiv s t X a) := by
    intro a
    apply Subtype.ext
    rw [graphNorm_val]
    exact cycleEquiv_push s t f a
  have hrange := range_map_of_square (cycleEquiv s t X) (cycleEquiv s t Y)
    ((NT0318R4GraphCycles.modulation ZLift s t).push f) N hnorm
  calc
    _ = (((NT0318R4GraphCycles.modulation ZLift s t).push f).range.map
        (cycleEquiv s t Y).toAddMonoidHom).index :=
      (AddSubgroup.index_map_equiv
        ((NT0318R4GraphCycles.modulation ZLift s t).push f).range
        (cycleEquiv s t Y)).symm
    _ = N.range.index := congrArg AddSubgroup.index hrange
    _ = n := by
      apply graphNorm_index _ hq _ _ (deckEquiv f e) _ _ _ _
        (deckEquiv_shift_comm f e s) (deckEquiv_shift_comm f e t)
        (fun x => Subtype.ext (e.2.2 x.1)) htrans n hn _ hconn
      intro y
      convert hcard y using 1
      congr 1
      ext x
      simp

theorem graph_cover_kernel (s t : G) {X Y : BSet G}
    [Nonempty (Vertices Y)] (f : X ⟶ Y) (e : ↥(deck G f))
    (hq : Function.Surjective (fixedMap (⊥ : Subgroup G) f))
    (htrans : ∀ x y : Vertices X,
      fixedMap (⊥ : Subgroup G) f x = fixedMap (⊥ : Subgroup G) f y →
      ∃ k : ℕ, (deckEquiv f e ^ k) x = y)
    (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : Vertices Y,
      (Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card = n)
    (hconn : ∀ x y : Vertices Y,
      ∃ g ∈ Subgroup.closure
        ({shiftEquiv s Y,shiftEquiv t Y} : Set (Equiv.Perm (Vertices Y))), g x = y) :
    ((NT0318R4GraphCycles.modulation ZLift s t).push f).ker =
      (((NT0318R4GraphCycles.modulation ZLift s t).pull (deckMor G f e)) -
        AddMonoidHom.id _).range := by
  let A := NT0318R4GraphCycles.modulation ZLift s t
  ext a
  constructor
  · intro ha
    have hp : pairMap (fiberPush (fixedMap (⊥ : Subgroup G) f))
        (cycleEquiv s t X a).1 = 0 := by
      rw [← cycleEquiv_push]
      change (cycleEquiv s t Y (A.push f a)).1 = 0
      rw [show A.push f a = 0 from ha,map_zero]
      rfl
    obtain ⟨c,hc,hc1,hc2⟩ := cyclic_kernel_lift
      (fixedMap (⊥ : Subgroup G) f) hq
      (shiftEquiv s X) (shiftEquiv t X) (deckEquiv f e)
      (shiftEquiv s Y) (shiftEquiv t Y)
      (fixedMap_shiftEquiv s f) (fixedMap_shiftEquiv t f)
      (deckEquiv_shift_comm f e s) (deckEquiv_shift_comm f e t)
      (fun x => Subtype.ext (e.2.2 x.1)) htrans n hn
      (by
        intro y
        convert hcard y using 1
        congr 1
        ext x
        simp) hconn (cycleEquiv s t X a).1 (cycleEquiv s t X a).2
      ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
    let b := (cycleEquiv s t X).symm ⟨c,hc⟩
    refine ⟨b,?_⟩
    change A.pull (deckMor G f e) b - b = a
    apply (cycleEquiv s t X).injective
    apply Subtype.ext
    rw [cycleEquiv_deckDifference]
    dsimp only [b]
    rw [AddEquiv.apply_symm_apply]
    exact Prod.ext hc1 hc2
  · rintro ⟨b,rfl⟩
    change A.push f (A.pull (deckMor G f e) b - b) = 0
    apply (cycleEquiv s t Y).injective
    apply Subtype.ext
    rw [cycleEquiv_push,cycleEquiv_deckDifference,map_zero]
    exact Prod.ext
      (fiberPush_delta_zero (fixedMap (⊥ : Subgroup G) f) (deckEquiv f e)
        (fun x => Subtype.ext (e.2.2 x.1)) (cycleEquiv s t X b).1.1)
      (fiberPush_delta_zero (fixedMap (⊥ : Subgroup G) f) (deckEquiv f e)
        (fun x => Subtype.ext (e.2.2 x.1)) (cycleEquiv s t X b).1.2)

theorem deckEquiv_pow_apply {X Y : BSet G} (f : X ⟶ Y) (e : ↥(deck G f))
    (n : ℕ) (x : Vertices X) :
    ((deckEquiv f e ^ n) x).1 = ((e ^ n).1 : Equiv.Perm X.carrier) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, Subgroup.coe_mul]
    change e.1 (((deckEquiv f e ^ n) x).1) = _
    rw [ih]

theorem cyclic_fiber_orbit {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (e : ↥(deck G f))
    (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n)
    (x y : Vertices X)
    (hxy : fixedMap (⊥ : Subgroup G) f x = fixedMap (⊥ : Subgroup G) f y) :
    ∃ n : ℕ, (deckEquiv f e ^ n) x = y := by
  obtain ⟨ε,hε,hεxy⟩ := hf.2.2 x.1 y.1 (congrArg Subtype.val hxy)
  obtain ⟨n,hn⟩ := he ⟨ε,hε⟩
  refine ⟨n,Subtype.ext ?_⟩
  rw [deckEquiv_pow_apply, ← hn]
  exact hεxy

def vertexOf (X : BSet G) (x : X.carrier) : Vertices X :=
  ⟨x,by intro r hr; rw [Subgroup.mem_bot.mp hr]; exact one_smul _ _⟩

noncomputable def vertexEquiv (X : BSet G) : Vertices X ≃ X.carrier where
  toFun := Subtype.val
  invFun := vertexOf X
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedMap_bot_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) :
    Function.Surjective (fixedMap (⊥ : Subgroup G) f) := by
  intro y
  obtain ⟨x,hx⟩ := hf y.1
  exact ⟨vertexOf X x,Subtype.ext hx⟩

noncomputable def vertexFiberEquiv {X Y : BSet G} (f : X ⟶ Y) (y : Vertices Y) :
    {x : Vertices X // fixedMap (⊥ : Subgroup G) f x = y} ≃
      {x : X.carrier // f.1 x = y.1} where
  toFun x := ⟨x.1.1,congrArg Subtype.val x.2⟩
  invFun x := ⟨vertexOf X x.1,Subtype.ext x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedMap_bot_fiber_card {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (y : Vertices Y) :
    (Finset.univ.filter
      (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card =
      Nat.card ↥(deck G f) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (vertexFiberEquiv f y)]
  obtain ⟨x,hx⟩ :=
    IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f y.1
  rw [← hx]
  exact (Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.deck_card_eq_fiber_card G f hf x).symm

theorem hyp19_of_graph_connected (s t : G)
    (hconn : ∀ (X : BSet G), IsConn G X → ∀ x y : Vertices X,
      ∃ g ∈ Subgroup.closure
        ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))), g x = y) :
    IV_6_ex19.Hyp19 G (NT0318R4GraphCycles.modulation ZLift s t) := by
  intro X Y f hf e he y
  letI : Nonempty (Vertices X) := ⟨vertexOf X (Classical.choice hf.1.1)⟩
  letI : Nonempty (Vertices Y) := ⟨vertexOf Y y⟩
  have hq := fixedMap_bot_surjective f
    (IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f)
  have hn : 0 < Nat.card ↥(deck G f) := Nat.card_pos
  have hc := fixedMap_bot_fiber_card f hf
  constructor
  · rw [graph_cover_index s t f e hq (cyclic_fiber_orbit f hf e he)
      (Nat.card ↥(deck G f)) hn hc (hconn X hf.1)]
    obtain ⟨x,hx⟩ := IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f y
    rw [← hx]
    exact Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.deck_card_eq_fiber_card G f hf x
  · exact graph_cover_kernel s t f e hq (cyclic_fiber_orbit f hf e he)
      (Nat.card ↥(deck G f)) hn hc (hconn Y hf.2.1)

theorem functions_push_pull (C : Type u) [AddCommGroup C]
    {X Y : BSet G} (f : X ⟶ Y) (n : ℕ)
    (hcard : ∀ y : Vertices Y,
      (Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card = n)
    (a : (NT0318R4GraphCycles.functions C).obj Y) :
    (NT0318R4GraphCycles.functions C).push f
      ((NT0318R4GraphCycles.functions C).pull f a) = n • a := by
  funext y
  change NT0318R4FixedPointModulation.push (⊥ : Subgroup G) C f
    (NT0318R4FixedPointModulation.pull (⊥ : Subgroup G) C f a) y = n • a y
  rw [NT0318R4FixedPointModulation.push_apply]
  calc
    _ = ∑ x ∈ Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y), a y := by
      apply Finset.sum_congr rfl
      intro x hx
      change a (fixedMap (⊥ : Subgroup G) f x) = a y
      rw [(Finset.mem_filter.mp hx).2]
    _ = n • a y := by rw [Finset.sum_const,hcard]

theorem graph_push_pull (C : Type u) [AddCommGroup C] (s t : G)
    {X Y : BSet G} (f : X ⟶ Y) (n : ℕ)
    (hcard : ∀ y : Vertices Y,
      (Finset.univ.filter
        (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card = n)
    (a : (NT0318R4GraphCycles.modulation C s t).obj Y) :
    (NT0318R4GraphCycles.modulation C s t).push f
      ((NT0318R4GraphCycles.modulation C s t).pull f a) = n • a := by
  apply Subtype.ext
  exact Prod.ext (functions_push_pull C f n hcard a.1.1)
    (functions_push_pull C f n hcard a.1.2)

theorem graph_degree_bound (C : Type u) [AddCommGroup C] (s t : G)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (y : Y.carrier) (b : (NT0318R4GraphCycles.modulation C s t).obj Y) :
    (Nat.card {a : X.carrier // f.1 a = y}) • b ∈
      ((NT0318R4GraphCycles.modulation C s t).push f).range := by
  have hcard : Nat.card ↥(deck G f) = Nat.card {a : X.carrier // f.1 a = y} := by
    obtain ⟨x,hx⟩ := IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f y
    rw [← hx]
    exact Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.deck_card_eq_fiber_card G f hf x
  refine ⟨(NT0318R4GraphCycles.modulation C s t).pull f b,?_⟩
  rw [graph_push_pull C s t f (Nat.card ↥(deck G f))
    (fixedMap_bot_fiber_card f hf) b,hcard]


end NT0318R5GraphHyp19

end NT0319Inline9


/- Inlined from .workspace/tmp/NT0318R5GraphConnected.lean, preserving source attribution. -/
section NT0319Inline10

set_option maxHeartbeats 400000

/-! Topological generation is sufficient for connectedness of every finite
action graph. This uses only the open-stabilizer definition of a BSet. -/
namespace NT0318R5GraphConnected
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0318R4GraphCycles NT0318R5GraphHyp19

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def shiftHom (X : BSet G) : G →* Equiv.Perm (Vertices X) where
  toFun g := shiftEquiv g X
  map_one' := by apply Equiv.Perm.ext; intro x; exact shift_one x
  map_mul' g h := by apply Equiv.Perm.ext; intro x; exact (shift_mul g h x).symm

theorem shift_mem_closure (s t : G) (X : BSet G) {g : G}
    (hg : g ∈ Subgroup.closure ({s,t} : Set G)) :
    shiftEquiv g X ∈ Subgroup.closure
      ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))) := by
  let K := Subgroup.closure
    ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X)))
  have hle : Subgroup.closure ({s,t} : Set G) ≤ K.comap (shiftHom X) := by
    apply (Subgroup.closure_le _).2
    intro a ha
    rcases ha with rfl | ha
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hat : a = t := Set.mem_singleton_iff.mp ha
      subst a
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact hle hg

theorem graph_connected_of_topological_generation (s t : G)
    (hgen : (Subgroup.closure ({s,t} : Set G)).topologicalClosure = ⊤)
    (X : BSet G) (hX : IsConn G X) (x y : Vertices X) :
    ∃ g ∈ Subgroup.closure
      ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))), g x = y := by
  let H := Subgroup.closure ({s,t} : Set G)
  have hdense : Dense (H : Set G) := by
    rw [dense_iff_closure_eq,← Subgroup.topologicalClosure_coe]
    rw [show H.topologicalClosure = ⊤ from hgen]
    rfl
  obtain ⟨g,hg⟩ := hX.2 x.1 y.1
  let U : Set G := {h | (g⁻¹ * h) • x.1 = x.1}
  have hU : IsOpen U :=
    (X.cont x.1).preimage (continuous_const.mul continuous_id)
  have hgU : g ∈ U := by
    change (g⁻¹ * g) • x.1 = x.1
    simp
  obtain ⟨h,hhH,hhU⟩ := hdense.exists_mem_open hU ⟨g,hgU⟩
  refine ⟨shiftEquiv h X,shift_mem_closure s t X hhH,Subtype.ext ?_⟩
  change h • x.1 = y.1
  have hh : (g⁻¹ * h) • x.1 = x.1 := hhU
  have hh' := congrArg (fun a : X.carrier => g • a) hh
  simpa only [← mul_smul,mul_inv_cancel_left,hg] using hh'

theorem hyp19_of_topological_generation (s t : G)
    (hgen : (Subgroup.closure ({s,t} : Set G)).topologicalClosure = ⊤) :
    IV_6_ex19.Hyp19 G (NT0318R4GraphCycles.modulation ZLift s t) :=
  hyp19_of_graph_connected s t
    (graph_connected_of_topological_generation s t hgen)

end NT0318R5GraphConnected

end NT0319Inline10


/- Inlined from .workspace/tmp/NT0318R5SimpleProductGeneration.lean, preserving source attribution. -/
section NT0319Inline11

set_option maxHeartbeats 400000

/-! Two generators for a product of a simple group and a procyclic group.
The finite factor enters on one axis; simplicity separates the two factors. -/
namespace NT0318R5SimpleProductGeneration

variable {P Q : Type*} [Group P] [Group Q] [IsSimpleGroup P]

theorem first_axis_le (a b : P) (z : Q) (ha : a ≠ 1)
    (hgen : Subgroup.closure ({a,b} : Set P) = ⊤)
    (K : Subgroup (P × Q)) (haK : (a,1) ∈ K) (hbK : (b,z) ∈ K) :
    ∀ p : P, (p,1) ∈ K := by
  have hfst : ∀ p : P, ∃ k ∈ K, k.1 = p := by
    have hle : Subgroup.closure ({a,b} : Set P) ≤ K.map (MonoidHom.fst P Q) := by
      apply (Subgroup.closure_le _).2
      intro p hp
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with hp | hp
      · exact ⟨(a,1),haK,hp.symm⟩
      · exact ⟨(b,z),hbK,hp.symm⟩
    rw [hgen] at hle
    intro p
    exact hle (Subgroup.mem_top p)
  let N := K.comap (MonoidHom.inl P Q)
  letI : N.Normal := by
    constructor
    intro n hn p
    obtain ⟨k,hk,hkp⟩ := hfst p
    change (p*n*p⁻¹,1) ∈ K
    have hn' : (n,1) ∈ K := hn
    have he : ((p*n*p⁻¹,1) : P × Q) = k*(n,1)*k⁻¹ := by
      apply Prod.ext
      · simp only [Prod.fst_mul,Prod.fst_inv,hkp]
      · simp
    rw [he]
    exact K.mul_mem (K.mul_mem hk hn') (K.inv_mem hk)
  have hN : N = ⊤ := by
    rcases (inferInstance : N.Normal).eq_bot_or_eq_top with h | h
    · have ham : a ∈ N := haK
      rw [h] at ham
      exact False.elim (ha (Subgroup.mem_bot.mp ham))
    · exact h
  intro p
  have hp : p ∈ N := by rw [hN]; trivial
  exact hp

theorem second_generator_mem (a b : P) (z : Q) (ha : a ≠ 1)
    (hgen : Subgroup.closure ({a,b} : Set P) = ⊤)
    (K : Subgroup (P × Q)) (haK : (a,1) ∈ K) (hbK : (b,z) ∈ K) :
    (1,z) ∈ K := by
  have haxis := first_axis_le a b z ha hgen K haK hbK b⁻¹
  simpa using K.mul_mem haxis hbK

variable [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q]

theorem topologically_generate_product (a b : P) (z : Q) (ha : a ≠ 1)
    (hgen : Subgroup.closure ({a,b} : Set P) = ⊤)
    (hz : (Subgroup.zpowers z).topologicalClosure = ⊤) :
    (Subgroup.closure ({(a,1),(b,z)} : Set (P × Q))).topologicalClosure = ⊤ := by
  let K := (Subgroup.closure ({(a,1),(b,z)} : Set (P × Q))).topologicalClosure
  have haK : (a,1) ∈ K := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Set.mem_insert _ _))
  have hbK : (b,z) ∈ K := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hzK := second_generator_mem a b z ha hgen K haK hbK
  have haxis := first_axis_le a b z ha hgen K haK hbK
  have hsecond : ∀ q : Q, (1,q) ∈ K := by
    have hle : Subgroup.zpowers z ≤ K.comap (MonoidHom.inr P Q) := by
      exact (Subgroup.zpowers_le).2 hzK
    have hKclosed : IsClosed (K : Set (P × Q)) :=
      Subgroup.isClosed_topologicalClosure _
    have hclosed : IsClosed ((K.comap (MonoidHom.inr P Q) : Subgroup Q) : Set Q) :=
      hKclosed.preimage (continuous_const.prodMk continuous_id)
    have hcl := Subgroup.topologicalClosure_minimal _ hle hclosed
    rw [hz] at hcl
    intro q
    exact hcl (Subgroup.mem_top q)
  apply top_unique
  intro g _
  rcases g with ⟨p,q⟩
  simpa using K.mul_mem (haxis p) (hsecond q)

end NT0318R5SimpleProductGeneration

end NT0319Inline11


/- Inlined from .workspace/tmp/NT0318R5A5Generators.lean, preserving source attribution. -/
section NT0319Inline12

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-! A concrete two-generator certificate for A5, checked by kernel
reduction over its finite permutation representation. -/
namespace NT0318R5A5Generators
abbrev A5 := alternatingGroup (Fin 5)

def a : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,by
  change Equiv.Perm.sign _ = 1
  decide⟩
def b : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2 *
  Equiv.swap 2 3 * Equiv.swap 3 4,by
  change Equiv.Perm.sign _ = 1
  decide⟩

def words : ℕ → Finset A5
  | 0 => {1}
  | n+1 => words n ∪ (words n).image (a * ·) ∪ (words n).image (b * ·)

theorem words_mem_closure (n : ℕ) :
    ∀ g ∈ words n, g ∈ Subgroup.closure ({a,b} : Set A5) := by
  induction n with
  | zero =>
    intro g hg
    have hg' : g = 1 := by simpa [words] using hg
    rw [hg']
    exact Subgroup.one_mem _
  | succ n ih =>
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact ih g hg
      · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Set.mem_insert a _)) (ih h hh)
    · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure
          (Set.mem_insert_of_mem a (Set.mem_singleton b))) (ih h hh)

theorem words_full : words 10 = Finset.univ := by decide

theorem generate : Subgroup.closure ({a,b} : Set A5) = ⊤ := by
  apply top_unique
  intro g _
  apply words_mem_closure 10 g
  rw [words_full]
  exact Finset.mem_univ g

theorem a_ne_one : a ≠ 1 := by decide

end NT0318R5A5Generators

end NT0319Inline12


/- Inlined from .workspace/tmp/NT0318R5A5GraphModel.lean, preserving source attribution. -/
section NT0319Inline13

set_option maxHeartbeats 400000

/-! The graph modulation on A5 times the profinite integers satisfies
the exact cyclic norm hypothesis. The valuation data is still separate. -/
namespace NT0318R5A5GraphModel
noncomputable section
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common
open NT0318R5A5Generators NT0318R5SimpleProductGeneration
open NT0318R5GraphHyp19 NT0318R5GraphConnected

local instance : TopologicalSpace A5 := ⊥
local instance : DiscreteTopology A5 := ⟨rfl⟩

abbrev G := A5 × Multiplicative ZHatModel

def z : Multiplicative ZHatModel := Multiplicative.ofAdd 1
def s : G := (a,1)
def t : G := (b,z)

theorem z_topologically_generates : (Subgroup.zpowers z).topologicalClosure = ⊤ := by
  let q : ZP Set.univ → ZHatModel := fun x p => x ⟨p,Set.mem_univ p⟩
  have hq : Function.Surjective q := by
    intro x
    exact ⟨(fun p => x p.1),rfl⟩
  have hqcont : Continuous q := continuous_pi (fun p => continuous_apply _)
  have hnat : DenseRange (fun n : ℕ => (n : ZHatModel)) := by
    exact hq.denseRange.comp zp_nat_diagonal_dense hqcont
  have hmul : DenseRange (fun n : ℕ => Multiplicative.ofAdd (n : ZHatModel)) := by
    exact (show Function.Surjective (Multiplicative.ofAdd : ZHatModel → _) from
      fun x => ⟨x.toAdd,rfl⟩).denseRange.comp hnat continuous_id
  have hsub : Set.range (fun n : ℕ => Multiplicative.ofAdd (n : ZHatModel)) ⊆
      (Subgroup.zpowers z : Set (Multiplicative ZHatModel)) := by
    rintro x ⟨n,rfl⟩
    change Multiplicative.ofAdd (n : ZHatModel) ∈ Subgroup.zpowers z
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(n : ℤ),?_⟩
    simp [z,← ofAdd_nsmul,nsmul_eq_mul]
  apply top_unique
  intro x _
  change x ∈ closure (Subgroup.zpowers z : Set (Multiplicative ZHatModel))
  exact closure_mono hsub (hmul x)

theorem generators : (Subgroup.closure ({s,t} : Set G)).topologicalClosure = ⊤ :=
  topologically_generate_product a b z a_ne_one generate z_topologically_generates

noncomputable def A : GModulation G :=
  NT0318R4GraphCycles.modulation ZLift s t

theorem hyp19 : IV_6_ex19.Hyp19 G A :=
  hyp19_of_topological_generation s t generators

end
end NT0318R5A5GraphModel

end NT0319Inline13


/- Inlined from .workspace/tmp/NT0318R5GraphHeight.lean, preserving source attribution. -/
section NT0319Inline14

set_option maxHeartbeats 400000

/-! Integral cycle weights and cyclic heights. This is the arithmetic
bridge needed to normalize the graph-cycle valuation. -/
namespace NT0318R5GraphHeight
open NT0318R4FiberExactness NT0318R4GraphBoundary
open scoped BigOperators
universe u
variable {I : Type u} [Fintype I]
attribute [local instance] Classical.propDecidable

theorem weighted_difference {C : Type*} [CommRing C]
    (s : Equiv.Perm I) (q a : I → C) :
    (∑ x : I, q x * (a (s x) - a x)) =
      ∑ x : I, (q (s.symm x) - q x) * a x := by
  rw [show (∑ x : I, q x * (a (s x) - a x)) =
      (∑ x : I, q x * a (s x)) - ∑ x : I, q x * a x by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]]
  rw [show (∑ x : I, q x * a (s x)) =
      ∑ x : I, q (s.symm x) * a x by
        simpa only [Equiv.symm_apply_apply] using
          (Equiv.sum_comp s (fun x => q (s.symm x) * a x))]
  rw [← Finset.sum_sub_distrib]
  congr 1
  funext x
  ring

theorem height_sum_cycle (s t : Equiv.Perm I) (m : ℕ) (q : I → ZMod m)
    (hs : ∀ x, q (s x) = q x) (ht : ∀ x, q (t x) = q x + 1)
    (a : (I → ℤ) × (I → ℤ)) (ha : boundary s t a = 0) :
    (∑ x : I, a.2 x : ℤ) % m = 0 := by
  have hz : (∑ x : I, q x *
      (((a.1 (s x) - a.1 x : ℤ) : ZMod m) +
        ((a.2 (t x) - a.2 x : ℤ) : ZMod m))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hh := congrFun ha x
    change a.1 (s x) - a.1 x + (a.2 (t x) - a.2 x) = 0 at hh
    rw [← Int.cast_add,hh,Int.cast_zero,mul_zero]
  simp only [Int.cast_sub,mul_add,Finset.sum_add_distrib] at hz
  rw [weighted_difference s q (fun x => (a.1 x : ZMod m)),
    weighted_difference t q (fun x => (a.2 x : ZMod m))] at hz
  have hs' : ∀ x, q (s.symm x) = q x := by
    intro x
    simpa only [Equiv.apply_symm_apply] using (hs (s.symm x)).symm
  have ht' : ∀ x, q (t.symm x) - q x = -1 := by
    intro x
    have hh := ht (t.symm x)
    simp only [Equiv.apply_symm_apply] at hh
    rw [hh]
    ring
  simp only [hs',sub_self,zero_mul,Finset.sum_const_zero,zero_add,ht',neg_one_mul,
    Finset.sum_neg_distrib,neg_eq_zero] at hz
  have hd : (m : ℤ) ∣ ∑ x : I, a.2 x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_sum] using hz
  exact Int.emod_eq_zero_of_dvd hd

noncomputable def cycleWeight (s t : Equiv.Perm I) :
    (boundary (C := ℤ) s t).ker →+ ℤ where
  toFun a := ∑ x : I, a.1.2 x
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

@[simp] theorem cycleWeight_apply (s t : Equiv.Perm I)
    (a : (boundary (C := ℤ) s t).ker) :
    cycleWeight s t a = ∑ x : I, a.1.2 x := rfl

theorem height_divides_cycleWeight (s t : Equiv.Perm I) (m : ℕ)
    (q : I → ZMod m) (hs : ∀ x, q (s x) = q x)
    (ht : ∀ x, q (t x) = q x + 1)
    (a : (boundary (C := ℤ) s t).ker) :
    (m : ℤ) ∣ cycleWeight s t a := by
  exact Int.dvd_of_emod_eq_zero (height_sum_cycle s t m q hs ht a.1 a.2)

noncomputable def edgeWeight : ((I → ℤ) × (I → ℤ)) →+ ℤ where
  toFun a := ∑ x : I, a.2 x
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

variable [Nonempty I]

noncomputable def pathChain (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) : (I → ℤ) × (I → ℤ) :=
  Classical.choose (zero_sum_mem_boundary s t hconn
    (Pi.single x 1 - Pi.single x0 1) (by simp [Finset.sum_sub_distrib]))

theorem pathChain_boundary (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) :
    boundary s t (pathChain s t hconn x0 x) = Pi.single x 1 - Pi.single x0 1 :=
  Classical.choose_spec (zero_sum_mem_boundary s t hconn
    (Pi.single x 1 - Pi.single x0 1) (by simp [Finset.sum_sub_distrib]))

theorem single_rotate (e : Equiv.Perm I) (x : I) (n : ℤ) :
    (fun y => (Pi.single (e x) n : I → ℤ) (e y)) = (Pi.single x n : I → ℤ) := by
  funext y
  by_cases h : x = y
  · subst y
    simp
  · simp [Pi.single_apply,h,fun he : e x = e y => h (e.injective he)]

theorem boundary_single_left (s t : Equiv.Perm I) (x : I) :
    boundary s t (Pi.single (s x) (1 : ℤ),0) =
      Pi.single x 1 - Pi.single (s x) 1 := by
  change (fun y => (Pi.single (s x) (1 : ℤ) : I → ℤ) (s y)) -
    Pi.single (s x) 1 + (0-0) = _
  rw [single_rotate,sub_self,add_zero]

theorem boundary_single_right (s t : Equiv.Perm I) (x : I) :
    boundary s t (0,Pi.single (t x) (1 : ℤ)) =
      Pi.single x 1 - Pi.single (t x) 1 := by
  change (0-0) + ((fun y => (Pi.single (t x) (1 : ℤ) : I → ℤ) (t y)) -
    Pi.single (t x) 1) = _
  rw [single_rotate,sub_self,zero_add]

noncomputable def universalHeight (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) : ℤ ⧸ (cycleWeight s t).range :=
  QuotientAddGroup.mk (-edgeWeight (pathChain s t hconn x0 x))

theorem universalHeight_step (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x y : I) (a : (I → ℤ) × (I → ℤ))
    (ha : boundary s t a = Pi.single x 1 - Pi.single y 1) :
    universalHeight s t hconn x0 y =
      universalHeight s t hconn x0 x + QuotientAddGroup.mk (edgeWeight a) := by
  let c := pathChain s t hconn x0 y - pathChain s t hconn x0 x + a
  have hc : boundary s t c = 0 := by
    dsimp only [c]
    rw [map_add,map_sub,pathChain_boundary,pathChain_boundary,ha]
    abel
  have hmem : edgeWeight c ∈ (cycleWeight s t).range := ⟨⟨c,hc⟩,rfl⟩
  have heq : (QuotientAddGroup.mk (edgeWeight c) : ℤ ⧸ (cycleWeight s t).range) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  dsimp only [c] at heq
  rw [map_add,map_sub,QuotientAddGroup.mk_add,QuotientAddGroup.mk_sub] at heq
  dsimp only [universalHeight]
  rw [QuotientAddGroup.mk_neg,QuotientAddGroup.mk_neg]
  apply eq_of_sub_eq_zero
  have hneg := congrArg Neg.neg heq
  convert hneg using 1 <;> abel

theorem universalHeight_s (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) :
    universalHeight s t hconn x0 (s x) = universalHeight s t hconn x0 x := by
  have hh := universalHeight_step s t hconn x0 x (s x)
    (Pi.single (s x) 1,0) (boundary_single_left s t x)
  simpa [edgeWeight] using hh

theorem universalHeight_t (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) :
    universalHeight s t hconn x0 (t x) = universalHeight s t hconn x0 x +
      QuotientAddGroup.mk (1 : ℤ) := by
  have hh := universalHeight_step s t hconn x0 x (t x)
    (0,Pi.single (t x) 1) (boundary_single_right s t x)
  simpa [edgeWeight] using hh

theorem universalHeight_root (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 : I) : universalHeight s t hconn x0 x0 = 0 := by
  have hc : boundary s t (pathChain s t hconn x0 x0) = 0 := by
    rw [pathChain_boundary,sub_self]
  have hmem : edgeWeight (pathChain s t hconn x0 x0) ∈ (cycleWeight s t).range :=
    ⟨⟨pathChain s t hconn x0 x0,hc⟩,rfl⟩
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ((cycleWeight s t).range.neg_mem hmem)

theorem universalHeight_t_pow (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) (n : ℕ) :
    universalHeight s t hconn x0 ((t ^ n) x) =
      universalHeight s t hconn x0 x + n • QuotientAddGroup.mk (1 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,universalHeight_t,ih,succ_nsmul]
    abel

theorem universalHeight_t_inv (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) :
    universalHeight s t hconn x0 (t⁻¹ x) =
      universalHeight s t hconn x0 x - QuotientAddGroup.mk (1 : ℤ) := by
  have h := universalHeight_t s t hconn x0 (t⁻¹ x)
  simp only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem universalHeight_t_zpow (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) (n : ℤ) :
    universalHeight s t hconn x0 ((t ^ n) x) =
      universalHeight s t hconn x0 x + n • QuotientAddGroup.mk (1 : ℤ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add,zpow_one,
      show t ^ (n : ℤ) * t = t * t ^ (n : ℤ) by group,
      Equiv.Perm.mul_apply,universalHeight_t,ih,add_zsmul,one_zsmul]
    abel
  | pred n ih =>
    rw [zpow_sub_one,
      show t ^ (-(n : ℤ)) * t⁻¹ = t⁻¹ * t ^ (-(n : ℤ)) by group]
    rw [Equiv.Perm.mul_apply,universalHeight_t_inv,ih]
    rw [sub_zsmul,one_zsmul]
    abel

theorem universalHeight_surjective (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 : I) : Function.Surjective (universalHeight s t hconn x0) := by
  intro q
  induction q using QuotientAddGroup.induction_on with | H q =>
    refine ⟨(t ^ q) x0,?_⟩
    rw [universalHeight_t_zpow,universalHeight_root,zero_add]
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    simp

theorem cycleWeight_finite_index (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y) :
    (cycleWeight s t).range.FiniteIndex := by
  letI : Finite (ℤ ⧸ (cycleWeight s t).range) :=
    Finite.of_surjective (universalHeight s t hconn (Classical.choice inferInstance))
      (universalHeight_surjective s t hconn _)
  exact ⟨Nat.card_pos.ne'⟩

theorem int_subgroup_eq_index_multiples (L : AddSubgroup ℤ) :
    L = AddSubgroup.zmultiples (L.index : ℤ) := by
  obtain ⟨a,ha⟩ := Int.subgroup_cyclic L
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  rw [ha,Int.index_zmultiples,Int.zmultiples_natAbs]

noncomputable def cycleWeightDegree (s t : Equiv.Perm I) : ℕ :=
  (cycleWeight s t).range.index

theorem cycleWeightDegree_pos (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y) :
    0 < cycleWeightDegree s t := by
  haveI := cycleWeight_finite_index s t hconn
  exact Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero

noncomputable def cycleWeightQuotientEquiv (s t : Equiv.Perm I) :
    (ℤ ⧸ (cycleWeight s t).range) ≃+ ZMod (cycleWeightDegree s t) := by
  rw [int_subgroup_eq_index_multiples (cycleWeight s t).range]
  exact Int.quotientZMultiplesNatEquivZMod _

noncomputable def cyclicHeight (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y)
    (x0 x : I) : ZMod (cycleWeightDegree s t) :=
  cycleWeightQuotientEquiv s t (universalHeight s t hconn x0 x)

theorem cycleWeightDegree_mem (s t : Equiv.Perm I) :
    (cycleWeightDegree s t : ℤ) ∈ (cycleWeight s t).range := by
  rw [int_subgroup_eq_index_multiples (cycleWeight s t).range]
  exact AddSubgroup.mem_zmultiples _

end NT0318R5GraphHeight

end NT0319Inline14


/- Inlined from .workspace/tmp/NT0318R5DegreeHeight.lean, preserving source attribution. -/
section NT0319Inline15

set_option maxHeartbeats 400000

/-! Comparison of graph heights with the degree image of a stabilizer. -/
namespace NT0318R5DegreeHeight
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
open NT0318R4GraphCycles NT0318R5GraphHyp19 NT0318R5GraphConnected
open NT0318R5GraphHeight
open scoped BigOperators

section OrbitHeight
variable {H C I : Type*} [Group H] [AddCommGroup C] [MulAction H I]

noncomputable def orbitRepresentative
    (htrans : ∀ x y : I, ∃ g : H, g • x = y) (x0 x : I) : H :=
  Classical.choose (htrans x0 x)

theorem orbitRepresentative_spec
    (htrans : ∀ x y : I, ∃ g : H, g • x = y) (x0 x : I) :
    orbitRepresentative htrans x0 x • x0 = x := Classical.choose_spec (htrans x0 x)

noncomputable def orbitHeight (d : H →* Multiplicative C)
    (htrans : ∀ x y : I, ∃ g : H, g • x = y) (x0 x : I) : C :=
  (d (orbitRepresentative htrans x0 x)).toAdd

theorem orbitHeight_equivariant (d : H →* Multiplicative C)
    (htrans : ∀ x y : I, ∃ g : H, g • x = y) (x0 : I)
    (hstab : ∀ g : H, g • x0 = x0 → d g = 1) (g : H) (x : I) :
    orbitHeight d htrans x0 (g • x) =
      (d g).toAdd + orbitHeight d htrans x0 x := by
  let a := orbitRepresentative htrans x0 x
  let b := orbitRepresentative htrans x0 (g • x)
  have ha : a • x0 = x := orbitRepresentative_spec htrans x0 x
  have hb : b • x0 = g • x := orbitRepresentative_spec htrans x0 (g • x)
  have hk : (b⁻¹ * g * a) • x0 = x0 := by
    rw [mul_smul,mul_smul,ha,← hb,inv_smul_smul]
  have hd := hstab (b⁻¹ * g * a) hk
  rw [map_mul,map_mul,map_inv] at hd
  have he : d b = d g * d a := by
    calc
      d b = d b * 1 := (mul_one _).symm
      _ = d b * ((d b)⁻¹ * d g * d a) := congrArg (d b * ·) hd.symm
      _ = d g * d a := by group
  exact congrArg Multiplicative.toAdd he

theorem orbitHeight_root (d : H →* Multiplicative C)
    (htrans : ∀ x y : I, ∃ g : H, g • x = y) (x0 : I)
    (hstab : ∀ g : H, g • x0 = x0 → d g = 1) :
    orbitHeight d htrans x0 x0 = 0 := by
  change (d (orbitRepresentative htrans x0 x0)).toAdd = 0
  rw [hstab _ (orbitRepresentative_spec htrans x0 x0)]
  rfl

end OrbitHeight

section WeightedHeight
variable {I C : Type*} [Fintype I] [AddCommGroup C]

theorem weighted_difference_add (e : Equiv.Perm I) (q : I → C) (a : I → ℤ) :
    (∑ x : I, (a (e x) - a x) • q x) =
      ∑ x : I, a x • (q (e.symm x) - q x) := by
  simp only [sub_zsmul,smul_sub,← sub_eq_add_neg,Finset.sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun x => a x • q (e.symm x)))

theorem height_kills_cycleWeight (s t : Equiv.Perm I) (q : I → C) (c : C)
    (hs : ∀ x, q (s x) = q x) (ht : ∀ x, q (t x) = q x + c)
    (a : (NT0318R4GraphBoundary.boundary (C := ℤ) s t).ker) :
    cycleWeight s t a • c = 0 := by
  have hz : (∑ x : I, (a.1.1 (s x) - a.1.1 x +
      (a.1.2 (t x) - a.1.2 x)) • q x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have ha := congrFun a.2 x
    change a.1.1 (s x) - a.1.1 x + (a.1.2 (t x) - a.1.2 x) = 0 at ha
    rw [ha,zero_smul]
  simp only [add_zsmul,Finset.sum_add_distrib] at hz
  rw [weighted_difference_add s q a.1.1,weighted_difference_add t q a.1.2] at hz
  have hs' : ∀ x, q (s.symm x) = q x := by
    intro x
    simpa only [Equiv.apply_symm_apply] using (hs (s.symm x)).symm
  have ht' : ∀ x, q (t.symm x) - q x = -c := by
    intro x
    have hh := ht (t.symm x)
    simp only [Equiv.apply_symm_apply] at hh
    rw [hh]
    abel
  simp only [hs',sub_self,smul_zero,Finset.sum_const_zero,zero_add,ht',smul_neg,
    Finset.sum_neg_distrib,neg_eq_zero] at hz
  simpa only [cycleWeight_apply,Finset.sum_smul] using hz
end WeightedHeight

section ActualDegree
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def degreeQuotientHom
    (d : G → ZHatModel) (hd : ∀ g h, d (g*h) = d g + d h)
    (D : AddSubgroup ZHatModel) : G →* Multiplicative (ZHatModel ⧸ D) where
  toFun g := Multiplicative.ofAdd (QuotientAddGroup.mk (d g))
  map_one' := by
    have h0 : d 1 = 0 := by have h := hd 1 1; simpa using h
    change QuotientAddGroup.mk (d 1) = 0
    rw [h0,QuotientAddGroup.mk_zero]
  map_mul' g h := by
    change (QuotientAddGroup.mk (d (g*h)) : ZHatModel ⧸ D) =
      QuotientAddGroup.mk (d g) + QuotientAddGroup.mk (d h)
    rw [hd,QuotientAddGroup.mk_add]

theorem degreeQuotient_stabilizer
    (d : G → ZHatModel) (hd : ∀ g h, d (g*h) = d g + d h)
    (X : BSet G) (x0 : Vertices X) (g : G) (hg : g • x0.1 = x0.1) :
    degreeQuotientHom d hd (dImg G d x0.1) g = 1 := by
  change QuotientAddGroup.mk (d g) = (0 : ZHatModel ⧸ dImg G d x0.1)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨g,hg,rfl⟩

theorem cycleWeightDegree_mem_dImg
    (d : G → ZHatModel) (hd : ∀ g h, d (g*h) = d g + d h)
    (s t : G) (hs : d s = 0) (ht : d t = 1)
    (X : BSet G) (hX : IsConn G X) (x0 : Vertices X)
    (hconn : ∀ x y : Vertices X,
      ∃ g ∈ Subgroup.closure
        ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))), g x = y) :
    (cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) : ZHatModel) ∈
      dImg G d x0.1 := by
  letI : Nonempty (Vertices X) := ⟨x0⟩
  let D := dImg G d x0.1
  let f := degreeQuotientHom d hd D
  let trans : ∀ x y : X.carrier, ∃ g : G, g • x = y := hX.2
  let q : Vertices X → ZHatModel ⧸ D := fun x => orbitHeight f trans x0.1 x.1
  have hstab : ∀ g : G, g • x0.1 = x0.1 → f g = 1 :=
    degreeQuotient_stabilizer d hd X x0
  have hqs : ∀ x, q (shiftEquiv s X x) = q x := by
    intro x
    have he := orbitHeight_equivariant f trans x0.1 hstab s x.1
    change q (shiftEquiv s X x) =
      QuotientAddGroup.mk (d s) + q x at he
    simpa only [hs,QuotientAddGroup.mk_zero,zero_add] using he
  have hqt : ∀ x, q (shiftEquiv t X x) = q x + QuotientAddGroup.mk (1 : ZHatModel) := by
    intro x
    have he := orbitHeight_equivariant f trans x0.1 hstab t x.1
    change q (shiftEquiv t X x) =
      QuotientAddGroup.mk (d t) + q x at he
    simpa only [ht,add_comm] using he
  obtain ⟨c,hc⟩ := cycleWeightDegree_mem (shiftEquiv s X) (shiftEquiv t X)
  have hzero := height_kills_cycleWeight (shiftEquiv s X) (shiftEquiv t X)
    q (QuotientAddGroup.mk (1 : ZHatModel)) hqs hqt c
  rw [hc] at hzero
  apply (QuotientAddGroup.eq_zero_iff _).mp
  have hcast :
      (cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) : ℤ) • (1 : ZHatModel) =
      (cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) : ZHatModel) := by simp
  rw [← hcast,QuotientAddGroup.mk_zsmul]
  exact hzero

theorem index_dvd_natCast_mem (D : AddSubgroup ZHatModel) (hD : D.index ≠ 0)
    (n : ℕ) (hn : (n : ZHatModel) ∈ D) : D.index ∣ n := by
  rw [NT0315ZHatClassification.subgroup_eq_mul_range D hD] at hn
  obtain ⟨w,hw⟩ := hn
  have he := congrArg NT0315ZHatClassification.modelZHatEquiv hw
  change NT0315ZHatClassification.modelZHatEquiv (D.index • w) =
    NT0315ZHatClassification.modelZHatEquiv (n : ZHatModel) at he
  rw [map_nsmul,NT0315ZHatClassification.modelZHatEquiv_natCast] at he
  have hred := congrArg (ClassFormation.zHatReduction D.index (Nat.pos_of_ne_zero hD)) he
  rw [map_nsmul] at hred
  have hzero : (n : ZMod D.index) = 0 := by
    simpa [nsmul_eq_mul] using hred.symm
  exact (ZMod.natCast_eq_zero_iff n D.index).mp hzero

/- Adapted from NT0317Open's private finite-index argument in the R2
standalone proof; the subgroup containment suffices, so no private API is used. -/
theorem dImg_index_nonzero
    (d : G → ZHatModel) (hd : ∀ g h, d (g*h) = d g + d h)
    (hdsurj : Function.Surjective d) {X : BSet G} (x : X.carrier) :
    (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' := H.toAddSubgroup
  let D : Additive G →+ ZHatModel :=
    { toFun := fun g => d g.toMul
      map_zero' := by have h := hd 1 1; simpa using h
      map_add' := fun g h => hd g.toMul h.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨g,hg⟩ := hdsurj z
    exact ⟨Additive.ofMul g,hg⟩
  have hle : H'.map D ≤ dImg G d x := by
    rintro z ⟨g,hg,rfl⟩
    exact AddSubgroup.subset_closure ⟨g.toMul,hg,rfl⟩
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  apply ne_zero_of_dvd_ne_zero H.index_ne_zero_of_finite
  apply dvd_trans (AddSubgroup.index_dvd_of_le hle)
  rw [← Subgroup.index_toAddSubgroup]
  exact H'.index_map_dvd hD

theorem absoluteDegree_dvd_cycleWeightDegree
    (d : G → ZHatModel) (hd : ∀ g h, d (g*h) = d g + d h)
    (hdsurj : Function.Surjective d)
    (s t : G) (hs : d s = 0) (ht : d t = 1)
    (X : BSet G) (hX : IsConn G X) (x0 : Vertices X)
    (hconn : ∀ x y : Vertices X,
      ∃ g ∈ Subgroup.closure
        ({shiftEquiv s X,shiftEquiv t X} : Set (Equiv.Perm (Vertices X))), g x = y) :
    DegreeModulation.absoluteDegree G d x0.1 ∣
      cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) := by
  apply index_dvd_natCast_mem
    (dImg G d x0.1)
    (dImg_index_nonzero d hd hdsurj x0.1)
  exact cycleWeightDegree_mem_dImg d hd s t hs ht X hX x0 hconn

end ActualDegree

end NT0318R5DegreeHeight

end NT0319Inline15


/- Inlined from .workspace/tmp/NT0318R5HeightCharacter.lean, preserving source attribution. -/
section NT0319Inline16

set_option maxHeartbeats 400000

/-! A height translated by topological generators is translated by the
whole group. Its translation amount is an actual character. -/
namespace NT0318R5HeightCharacter
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable {C : Type v} [AddCommGroup C]

def translationSubgroup (X : BSet G) (q : X.carrier → C) : Subgroup G where
  carrier := {g | ∃ c : C, ∀ x, q (g • x) = q x + c}
  one_mem' := ⟨0,by intro x; simp⟩
  mul_mem' := by
    rintro g h ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,?_⟩
    intro x
    rw [mul_smul,hc,hd]
    abel
  inv_mem' := by
    rintro g ⟨c,hc⟩
    refine ⟨-c,?_⟩
    intro x
    have h := hc (g⁻¹ • x)
    rw [smul_inv_smul] at h
    exact eq_add_neg_iff_add_eq.mpr h.symm

theorem translations_of_topological_generators (s t : G)
    (hgen : (Subgroup.closure ({s,t} : Set G)).topologicalClosure = ⊤)
    (X : BSet G) (q : X.carrier → C)
    (hs : s ∈ translationSubgroup X q) (ht : t ∈ translationSubgroup X q) :
    ∀ g : G, g ∈ translationSubgroup X q := by
  let K := translationSubgroup X q
  have hker : actionKernel G X ≤ K := by
    intro g hg
    refine ⟨0,?_⟩
    intro x
    have hx := actionKernel_le_stabilizer G X x hg
    change g • x = x at hx
    rw [hx,add_zero]
  have hclosed : IsClosed (K : Set G) :=
    K.isClosed_of_isOpen (Subgroup.isOpen_mono hker (actionKernel_isOpen G X))
  have hle : Subgroup.closure ({s,t} : Set G) ≤ K := by
    apply (Subgroup.closure_le _).2
    intro g hg
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hs
    · exact ht
  have htop := Subgroup.topologicalClosure_minimal _ hle hclosed
  rw [hgen] at htop
  intro g
  exact htop (Subgroup.mem_top g)

theorem translation_amount (X : BSet G) (q : X.carrier → C) (x0 : X.carrier)
    (hall : ∀ g : G, g ∈ translationSubgroup X q) (g : G) (x : X.carrier) :
    q (g • x) = q x + (q (g • x0) - q x0) := by
  obtain ⟨c,hc⟩ := hall g
  rw [hc,hc]
  abel

noncomputable def heightCharacter (X : BSet G) (q : X.carrier → C)
    (x0 : X.carrier) (hall : ∀ g : G, g ∈ translationSubgroup X q) :
    G →* Multiplicative C where
  toFun g := Multiplicative.ofAdd (q (g • x0) - q x0)
  map_one' := by simp
  map_mul' g h := by
    change q ((g*h) • x0) - q x0 =
      (q (g • x0) - q x0) + (q (h • x0) - q x0)
    rw [mul_smul,translation_amount X q x0 hall g (h • x0)]
    abel

theorem heightCharacter_stabilizer (X : BSet G) (q : X.carrier → C)
    (x0 : X.carrier) (hall : ∀ g : G, g ∈ translationSubgroup X q)
    (g : G) (hg : g • x0 = x0) : heightCharacter X q x0 hall g = 1 := by
  change q (g • x0) - q x0 = 0
  rw [hg,sub_self]

def secondAddHom {P Z C : Type*} [Group P] [AddCommGroup Z] [AddCommGroup C]
    (χ : (P × Multiplicative Z) →* Multiplicative C) : Z →+ C where
  toFun z := (χ (1,Multiplicative.ofAdd z)).toAdd
  map_zero' := by
    change (χ 1).toAdd = 0
    rw [map_one]
    rfl
  map_add' z w := by
    simpa only [Prod.mk_mul_mk,one_mul] using
      congrArg Multiplicative.toAdd
        (χ.map_mul (1,Multiplicative.ofAdd z) (1,Multiplicative.ofAdd w))

@[simp] theorem secondAddHom_apply {P Z C : Type*} [Group P] [AddCommGroup Z]
    [AddCommGroup C] (χ : (P × Multiplicative Z) →* Multiplicative C) (z : Z) :
    secondAddHom χ z = (χ (1,Multiplicative.ofAdd z)).toAdd := rfl

end NT0318R5HeightCharacter

end NT0319Inline16


/- Inlined from .workspace/tmp/NT0318R5A5DegreeComparison.lean, preserving source attribution. -/
section NT0319Inline17

set_option maxHeartbeats 600000

/-! The integral graph's cyclic weight index equals the actual residue
degree for A5 times the profinite integers. -/
namespace NT0318R5A5DegreeComparison
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
open NT0318R5A5Generators NT0318R5GraphHyp19 NT0318R5GraphConnected
open NT0318R4GraphCycles NT0318R5GraphHeight NT0318R5DegreeHeight
open NT0318R5HeightCharacter NT0318R5A5GraphModel

noncomputable section
local instance : TopologicalSpace A5 := ⊥
local instance : DiscreteTopology A5 := ⟨rfl⟩
local instance : Group.IsPerfect A5 :=
  ⟨commutator_alternatingGroup_eq_top (by decide)⟩

def d (g : G) : ZHatModel := g.2.toAdd

theorem d_hom (g h : G) : d (g*h) = d g + d h := rfl

theorem d_surjective : Function.Surjective d :=
  fun z => ⟨(1,Multiplicative.ofAdd z),rfl⟩

theorem perfect_to_comm_trivial {P Q : Type*} [Group P] [CommGroup Q]
    [Group.IsPerfect P] (φ : P →* Q) (a : P) : φ a = 1 := by
  letI : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  letI : Subsingleton φ.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact congrArg Subtype.val (Subsingleton.elim (⟨φ a,⟨a,rfl⟩⟩ : φ.range) 1)

theorem cycleWeightDegree_dvd_absoluteDegree
    (X : BSet G) (hX : IsConn G X) (x0 : Vertices X) :
    cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) ∣
      DegreeModulation.absoluteDegree G d x0.1 := by
  letI : Nonempty (Vertices X) := ⟨x0⟩
  let hconn := graph_connected_of_topological_generation s t generators X hX
  let L := (cycleWeight (shiftEquiv s X) (shiftEquiv t X)).range
  let Q := ℤ ⧸ L
  let q : X.carrier → Q := fun x => universalHeight
    (shiftEquiv s X) (shiftEquiv t X) hconn x0 (vertexOf X x)
  have hs : s ∈ translationSubgroup X q := by
    refine ⟨0,?_⟩
    intro x
    simpa only [add_zero] using universalHeight_s
      (shiftEquiv s X) (shiftEquiv t X) hconn x0 (vertexOf X x)
  have ht : t ∈ translationSubgroup X q := by
    refine ⟨QuotientAddGroup.mk (1 : ℤ),?_⟩
    intro x
    exact universalHeight_t
      (shiftEquiv s X) (shiftEquiv t X) hconn x0 (vertexOf X x)
  let hall := translations_of_topological_generators s t generators X q hs ht
  let χ := heightCharacter X q x0.1 hall
  have hfirst : ∀ p : A5, χ (p,1) = 1 := by
    intro p
    exact perfect_to_comm_trivial (χ.comp (MonoidHom.inl A5 (Multiplicative ZHatModel))) p
  have hfactor : ∀ g : G, χ g = χ (1,g.2) := by
    intro g
    have he : g = (g.1,1) * (1,g.2) := by simp
    calc
      χ g = χ ((g.1,1) * (1,g.2)) := congrArg χ he
      _ = χ (1,g.2) := by rw [map_mul,hfirst,one_mul]
  let ψ : ZHatModel →+ Q := secondAddHom χ
  have hψone : ψ 1 = QuotientAddGroup.mk (1 : ℤ) := by
    have he := ht
    obtain ⟨c,hc⟩ := he
    have hstep := universalHeight_t
      (shiftEquiv s X) (shiftEquiv t X) hconn x0 x0
    change q (t • x0.1) = q x0.1 + QuotientAddGroup.mk (1 : ℤ) at hstep
    have hchar : (χ t).toAdd = QuotientAddGroup.mk (1 : ℤ) := by
      change q (t • x0.1) - q x0.1 = _
      rw [hstep]
      abel
    have heq := hfactor t
    change χ t = χ (1,z) at heq
    exact (congrArg Multiplicative.toAdd heq).symm.trans hchar
  have hsurj : Function.Surjective ψ := by
    intro r
    induction r using QuotientAddGroup.induction_on with | H r =>
      refine ⟨(r : ZHatModel),?_⟩
      rw [show (r : ZHatModel) = r • (1 : ZHatModel) by simp,map_zsmul,hψone,
        ← QuotientAddGroup.mk_zsmul]
      congr 1
      simp
  have hle : dImg G d x0.1 ≤ ψ.ker := by
    apply (AddSubgroup.closure_le _).2
    rintro z ⟨g,hg,rfl⟩
    change (χ (1,g.2)).toAdd = 0
    rw [← hfactor]
    rw [heightCharacter_stabilizer X q x0.1 hall g hg]
    rfl
  have hindex : ψ.ker.index = cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) := by
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
  rw [← hindex]
  exact AddSubgroup.index_dvd_of_le hle

theorem cycleWeightDegree_eq_absoluteDegree
    (X : BSet G) (hX : IsConn G X) (x0 : Vertices X) :
    cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) =
      DegreeModulation.absoluteDegree G d x0.1 := by
  apply Nat.dvd_antisymm (cycleWeightDegree_dvd_absoluteDegree X hX x0)
  exact absoluteDegree_dvd_cycleWeightDegree d d_hom d_surjective s t rfl rfl X hX x0
    (graph_connected_of_topological_generation s t generators X hX)

end
end NT0318R5A5DegreeComparison

end NT0319Inline17


/- Inlined from .workspace/tmp/NT0318R5NormalizedWeight.lean, preserving source attribution. -/
section NT0319Inline18

/-! Integer normalization of graph cycles.  This constructs the local
valuation without postulating a valuation or its image. -/
namespace NT0318R5NormalizedWeight
open NT0318R5GraphHeight

noncomputable section

variable {B : Type*} [AddCommGroup B]

theorem weight_divisible (w : B →+ ℤ) (b : B) : (w.range.index : ℤ) ∣ w b := by
  apply Int.mem_zmultiples_iff.mp
  rw [← int_subgroup_eq_index_multiples w.range]
  exact ⟨b,rfl⟩

noncomputable def normalize (w : B →+ ℤ) : B →+ ℤ where
  toFun b := (w b) / (w.range.index : ℤ)
  map_zero' := by simp
  map_add' a b := by
    rw [map_add]
    exact Int.add_ediv_of_dvd_left (weight_divisible w a)

theorem normalize_spec (w : B →+ ℤ) (b : B) :
    (w.range.index : ℤ) * normalize w b = w b := by
  exact Int.mul_ediv_cancel' (weight_divisible w b)

theorem normalize_surjective (w : B →+ ℤ) (hn : w.range.index ≠ 0) :
    Function.Surjective (normalize w) := by
  intro m
  have hmem : (w.range.index : ℤ) ∈ w.range := by
    have hm := AddSubgroup.mem_zmultiples (w.range.index : ℤ)
    exact (int_subgroup_eq_index_multiples w.range).ge hm
  obtain ⟨b,hb⟩ := hmem
  refine ⟨m • b,?_⟩
  change w (m • b) / (w.range.index : ℤ) = m
  rw [map_zsmul,hb,zsmul_eq_mul,mul_comm]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hn)

theorem normalize_eq_zero_iff (w : B →+ ℤ) (b : B) :
    normalize w b = 0 ↔ w b = 0 := by
  constructor
  · intro h
    rw [← normalize_spec w b,h,mul_zero]
  · intro h
    change w b / _ = 0
    simp [h]

open NT0318R4GraphBoundary
variable {I : Type*} [Fintype I] [Nonempty I]

noncomputable def normalizedCycleWeight (s t : Equiv.Perm I) :
    (boundary (C := ℤ) s t).ker →+ ℤ := normalize (cycleWeight s t)

theorem normalizedCycleWeight_surjective (s t : Equiv.Perm I)
    (hconn : ∀ x y : I,
      ∃ g ∈ Subgroup.closure ({s,t} : Set (Equiv.Perm I)), g x = y) :
    Function.Surjective (normalizedCycleWeight s t) :=
  normalize_surjective _ (cycleWeightDegree_pos s t hconn).ne'

theorem normalizedCycleWeight_spec (s t : Equiv.Perm I)
    (a : (boundary (C := ℤ) s t).ker) :
    (cycleWeightDegree s t : ℤ) * normalizedCycleWeight s t a = cycleWeight s t a :=
  normalize_spec _ _

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common
open NT0318R5A5GraphModel NT0318R5GraphHyp19 NT0318R5GraphConnected
open NT0318R4GraphCycles NT0318R5A5DegreeComparison

local instance : TopologicalSpace NT0318R5A5Generators.A5 := ⊥
local instance : DiscreteTopology NT0318R5A5Generators.A5 := ⟨rfl⟩

noncomputable def integerValuation (X : BSet G) (hX : IsConn G X) : A.obj X →+ ℤ := by
  letI : Nonempty (Vertices X) := ⟨vertexOf X hX.1.some⟩
  exact (normalizedCycleWeight (shiftEquiv s X) (shiftEquiv t X)).comp
    (cycleEquiv s t X).toAddMonoidHom

theorem integerValuation_surjective (X : BSet G) (hX : IsConn G X) :
    Function.Surjective (integerValuation X hX) := by
  letI : Nonempty (Vertices X) := ⟨vertexOf X hX.1.some⟩
  exact (normalizedCycleWeight_surjective (shiftEquiv s X) (shiftEquiv t X)
    (graph_connected_of_topological_generation s t generators X hX)).comp
      (cycleEquiv s t X).surjective

theorem integerValuation_spec (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (a : A.obj X) :
    (DegreeModulation.absoluteDegree G d x : ℤ) * integerValuation X hX a =
      cycleWeight (shiftEquiv s X) (shiftEquiv t X) (cycleEquiv s t X a) := by
  letI : Nonempty (Vertices X) := ⟨vertexOf X x⟩
  have he := cycleWeightDegree_eq_absoluteDegree X hX (vertexOf X x)
  change cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) =
    DegreeModulation.absoluteDegree G d x at he
  rw [← he]
  exact normalizedCycleWeight_spec _ _ _

end
end NT0318R5NormalizedWeight

end NT0319Inline18


/- Inlined from .workspace/tmp/NT0318R5ValuationNaturality.lean, preserving source attribution. -/
section NT0319Inline19

/-! Naturality of the normalized integer valuations on connected objects. -/
namespace NT0318R5ValuationNaturality
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory DegreeModulation
open NT0318R4GraphCycles NT0318R4FixedPointModulation
open NT0318R5GraphHyp19 NT0318R5GraphConnected NT0318R5GraphHeight
open NT0318R5A5GraphModel NT0318R5A5DegreeComparison NT0318R5NormalizedWeight
open Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19

noncomputable section
local instance : TopologicalSpace NT0318R5A5Generators.A5 := ⊥
local instance : DiscreteTopology NT0318R5A5Generators.A5 := ⟨rfl⟩
attribute [local instance] Classical.propDecidable

def weight (X : BSet G) : A.obj X →+ ℤ :=
  (cycleWeight (shiftEquiv s X) (shiftEquiv t X)).comp
    (cycleEquiv s t X).toAddMonoidHom

theorem weight_push {X Y : BSet G} (f : X ⟶ Y) (a : A.obj X) :
    weight Y (A.push f a) = weight X a := by
  change (∑ y : Vertices Y, (cycleEquiv s t Y (A.push f a)).1.2 y) = _
  rw [show (cycleEquiv s t Y (A.push f a)).1 = _ from cycleEquiv_push s t f a]
  change (∑ y : Vertices Y,
    NT0318R4GraphCyclicKernel.fiberPush (fixedMap (⊥ : Subgroup G) f)
      (cycleEquiv s t X a).1.2 y) = ∑ x : Vertices X, (cycleEquiv s t X a).1.2 x
  simp only [NT0318R4GraphCyclicKernel.fiberPush_apply]
  convert (Finset.sum_fiberwise (Finset.univ : Finset (Vertices X))
    (fixedMap (⊥ : Subgroup G) f) (cycleEquiv s t X a).1.2) using 1 <;>
    congr 1 <;> ext x <;> try simp
  apply Finset.sum_congr
  · ext i
    simp
  · intro i hi
    rfl

theorem degree_tower {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    absoluteDegree G d x = inertiaDeg G d f x * absoluteDegree G d (f.1 x) := by
  apply Eq.symm
  apply AddSubgroup.relIndex_mul_index
  apply (AddSubgroup.closure_le _).2
  rintro z ⟨g,hg,rfl⟩
  apply AddSubgroup.subset_closure
  exact ⟨g,stabilizer_le_map G f x hg,rfl⟩

theorem degree_ne_zero (X : BSet G) (hX : IsConn G X) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  letI : Nonempty (Vertices X) := ⟨vertexOf X x⟩
  have he := cycleWeightDegree_eq_absoluteDegree X hX (vertexOf X x)
  change cycleWeightDegree (shiftEquiv s X) (shiftEquiv t X) =
    absoluteDegree G d x at he
  rw [← he]
  exact (cycleWeightDegree_pos _ _
    (graph_connected_of_topological_generation s t generators X hX)).ne'

theorem integerValuation_push {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (x : X.carrier)
    (a : A.obj X) :
    integerValuation Y hY (A.push f a) = inertiaDeg G d f x • integerValuation X hX a := by
  apply mul_left_cancel₀ (show (absoluteDegree G d (f.1 x) : ℤ) ≠ 0 from
    by exact_mod_cast degree_ne_zero Y hY (f.1 x))
  rw [integerValuation_spec]
  change weight Y (A.push f a) = _
  rw [weight_push,nsmul_eq_mul]
  rw [show (absoluteDegree G d (f.1 x) : ℤ) *
      ((inertiaDeg G d f x : ℤ) * integerValuation X hX a) =
    (absoluteDegree G d x : ℤ) * integerValuation X hX a by
      rw [degree_tower f x,Nat.cast_mul]; ring]
  exact (integerValuation_spec X hX x a).symm

theorem weight_pull {X Y : BSet G} (f : X ⟶ Y) (n : ℕ)
    (hcard : ∀ y : Vertices Y,
      (Finset.univ.filter (fun x : Vertices X => fixedMap (⊥ : Subgroup G) f x = y)).card = n)
    (b : A.obj Y) : weight X (A.pull f b) = n • weight Y b := by
  change (∑ x : Vertices X, (cycleEquiv s t Y b).1.2
    (fixedMap (⊥ : Subgroup G) f x)) = n • ∑ y : Vertices Y, (cycleEquiv s t Y b).1.2 y
  apply NT0318R4GraphCyclicKernel.sum_pull _ n
  intro y
  convert hcard y using 1
  congr 1
  ext x
  simp

end
end NT0318R5ValuationNaturality

end NT0319Inline19

/- Inlined from .workspace/tmp/NT0319R3IntegerHyp18.lean. -/
section

/-! Completing Hyp18 from compatible integer values, cyclic Hyp19,
pull injectivity, full invariants descent, and the cohomological identity.
This is a reduction for the proposed graph model, not its instantiation. -/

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

namespace NT0319R3IntegerValuation
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R3ConnectedComparison
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

local instance : Nonempty Nat.Primes := ⟨⟨2,by decide⟩⟩

local instance : CharZero ZHatModel where
  cast_injective := by
    intro m n h
    exact Nat.cast_injective (congrFun h (⟨2,by decide⟩ : Nat.Primes))

/-- The actual integer subgroup inside the profinite integers. -/
noncomputable def integerSubgroup : AddSubgroup ZHatModel := (Int.castAddHom ZHatModel).range

/-- These arithmetic facts require no profinite-integer classification. -/
theorem integerSubgroup_henselian :
    (∀ m : ℤ, (m : ZHatModel) ∈ integerSubgroup) ∧
    (∀ n : ℕ, 0 < n → ∀ z ∈ integerSubgroup,
      ∃ (m : ℤ) (w : ZHatModel), w ∈ integerSubgroup ∧ z = (m : ZHatModel) + n • w) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ,
      (m : ZHatModel) ∈ (fun w => (n : ℤ) • w) '' (integerSubgroup : Set ZHatModel) →
      (n : ℤ) ∣ m) := by
  refine ⟨fun m => ⟨m,rfl⟩, ?_, ?_⟩
  · intro n hn z hz
    obtain ⟨m,rfl⟩ := hz
    exact ⟨m,0,⟨0,by simp⟩,by simp⟩
  · intro n hn m hm
    obtain ⟨w,⟨k,rfl⟩,hkm⟩ := hm
    refine ⟨k,?_⟩
    apply (Int.cast_injective (α := ZHatModel))
    change (m : ZHatModel) = (((n : ℤ) * k : ℤ) : ZHatModel)
    rw [Int.cast_mul]
    simpa only [zsmul_eq_mul] using hkm.symm

structure IntegerValuationData
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (A : GModulation G) where
  value : ∀ X : BSet G, IsConn G X → A.obj X →+ ℤ
  surjective_value : ∀ X hX, Function.Surjective (value X hX)
  pull : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (b : A.obj Y),
    value X hX (A.pull f b) = ramIdx G d hd f x • value Y hY b
  push : ∀ {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : A.obj X),
    value Y hY (A.push f a) = inertiaDeg G d f x • value X hX a

variable {G}
variable {d : G → ZHatModel} {hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ}
variable {A : GModulation G}
variable (Z : GModulation G)
  (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)

noncomputable def IntegerValuationData.connected
    (q : IntegerValuationData G d hd A) : ConnectedHomData A Z where
  app X hX := (ιZ X hX).symm.toAddMonoidHom.comp
    ((Int.castAddHom ZHatModel).comp (q.value X hX))
  pull hX hY f := by
    apply AddMonoidHom.ext
    intro b
    apply (ιZ _ hX).injective
    change ιZ _ hX ((ιZ _ hX).symm (q.value _ hX (A.pull f b) : ZHatModel)) =
      ιZ _ hX (Z.pull f ((ιZ _ hY).symm ((q.value _ hY b : ℤ) : ZHatModel)))
    rw [AddEquiv.apply_symm_apply]
    let x := Classical.choice hX.1
    rw [(hZ _ _ hX hY f x).1, (ιZ _ hY).apply_symm_apply,q.pull hX hY f x b]
    exact map_nsmul (Int.castAddHom ZHatModel) _ _
  push hX hY f := by
    apply AddMonoidHom.ext
    intro a
    apply (ιZ _ hY).injective
    change ιZ _ hY ((ιZ _ hY).symm (q.value _ hY (A.push f a) : ZHatModel)) =
      ιZ _ hY (Z.push f ((ιZ _ hX).symm ((q.value _ hX a : ℤ) : ZHatModel)))
    rw [AddEquiv.apply_symm_apply]
    let x := Classical.choice hX.1
    rw [(hZ _ _ hX hY f x).2, (ιZ _ hX).apply_symm_apply,q.push hX hY f x a]
    exact map_nsmul (Int.castAddHom ZHatModel) _ _

noncomputable def IntegerValuationData.hom
    (q : IntegerValuationData G d hd A) : GModulationHom G A Z :=
  (q.connected Z ιZ hZ).extension

theorem IntegerValuationData.hom_value
    (q : IntegerValuationData G d hd A)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    ιZ X hX ((q.hom Z ιZ hZ).app X a) = (q.value X hX a : ZHatModel) := by
  rw [IntegerValuationData.hom, ConnectedHomData.extension_on_connected]
  exact (ιZ X hX).apply_symm_apply _

theorem IntegerValuationData.hom_henselian
    (q : IntegerValuationData G d hd A) :
    IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A (q.hom Z ιZ hZ) := by
  refine ⟨integerSubgroup, integerSubgroup_henselian.1,
    integerSubgroup_henselian.2.1,integerSubgroup_henselian.2.2,?_⟩
  intro X hX
  ext z
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    change ιZ X hX ((q.hom Z ιZ hZ).app X a) ∈ integerSubgroup
    rw [q.hom_value]
    exact ⟨q.value X hX a,rfl⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨a,ha⟩ := q.surjective_value X hX m
    refine ⟨(q.hom Z ιZ hZ).app X a,⟨a,rfl⟩,?_⟩
    change ιZ X hX ((q.hom Z ιZ hZ).app X a) = (m : ZHatModel)
    rw [q.hom_value,ha]


theorem IntegerValuationData.hom_unit_iff
    (q : IntegerValuationData G d hd A)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    (q.hom Z ιZ hZ).app X a = 0 ↔ q.value X hX a = 0 := by
  constructor
  · intro ha
    have he := q.hom_value Z ιZ hZ X hX a
    rw [ha,map_zero] at he
    exact Int.cast_injective (α := ZHatModel) he.symm
  · intro ha
    apply (ιZ X hX).injective
    rw [map_zero,q.hom_value,ha,Int.cast_zero]

end NT0319R3IntegerValuation


/-! A new positive Ex20 route: the cyclic full-module norm-kernel equality
already gives unit norm-kernel exactness on unramified maps. This derives
one of the original Hyp18 obligations from Hyp19 and the valuation data. -/
namespace NT0319R3UnitKernel
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

variable (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
  (Z : GModulation G)
  (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
  (A : GModulation G) (v : GModulationHom G A Z)

include hZ in
theorem valuation_pull {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (b : A.obj Y) :
    ιZ X hX (v.app X (A.pull f b)) = ramIdx G d hd f x • ιZ Y hY (v.app Y b) := by
  have hn := DFunLike.congr_fun (v.natural_pull f) b
  change v.app X (A.pull f b) = Z.pull f (v.app Y b) at hn
  rw [hn]
  exact (hZ X Y hX hY f x).1 (v.app Y b)

include hZ in
theorem valuation_pull_unramified {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hu : Unramified G d hd f x) (b : A.obj Y) :
    ιZ X hX (v.app X (A.pull f b)) = ιZ Y hY (v.app Y b) := by
  rw [valuation_pull G d hd Z ιZ hZ A v hX hY f x b, show ramIdx G d hd f x = 1 from hu,
    one_nsmul]

/-- A deck transformation acts trivially on every pulled-back class. -/
theorem deck_pull_pull {X Y : BSet G} (f : X ⟶ Y) (e : ↥(deck G f)) (b : A.obj Y) :
    A.pull (deckMor G f e) (A.pull f b) = A.pull f b := by
  have he : deckMor G f e ≫ f = f := by
    apply Subtype.ext
    funext x
    exact e.2.2 x
  have hh := congrArg (fun q => A.pull q b) he
  change A.pull (deckMor G f e ≫ f) b = A.pull f b at hh
  rw [A.pull_comp] at hh
  exact hh

/-- The uniform image condition in the henselian valuation lets a class on
one connected object be matched in valuation by a class on another. -/
theorem exists_same_valuation
    (hv : IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A v)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y) (a : A.obj X) :
    ∃ b : A.obj Y, ιZ Y hY (v.app Y b) = ιZ X hX (v.app X a) := by
  obtain ⟨V,_,_,_,hV⟩ := hv
  have hvx : ιZ X hX (v.app X a) ∈ V := by
    rw [← hV X hX]
    exact ⟨v.app X a,⟨a,rfl⟩,rfl⟩
  rw [← hV Y hY] at hvx
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := hvx
  exact ⟨b,hb⟩

/-- Hyp19's full norm-kernel equality can be made exact inside units by
subtracting a pulled-back class of the same valuation. No extra descent
axiom is used in this step. -/
theorem unit_norm_kernel_exact
    (hv : IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A v)
    (h19 : IV_6_ex19.Hyp19 G A)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (x : X.carrier) (hu : Unramified G d hd f x)
    (e : ↥(deck G f)) (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n)
    (a : A.obj X) (ha : v.app X a = 0) :
    A.push f a = 0 ↔ ∃ a' : A.obj X, v.app X a' = 0 ∧
      A.pull (deckMor G f e) a' - a' = a := by
  have hker := (h19 X Y f hf e he (f.1 x)).2
  constructor
  · intro hn
    have hmem : a ∈ (A.push f).ker := hn
    rw [hker] at hmem
    obtain ⟨a',ha'⟩ := hmem
    have ha'' : A.pull (deckMor G f e) a' - a' = a := ha'
    obtain ⟨b,hb⟩ := exists_same_valuation G d hd Z ιZ hZ A v hv hf.1 hf.2.1 a'
    refine ⟨a' - A.pull f b, ?_, ?_⟩
    · apply (ιZ X hf.1).injective
      rw [map_zero,map_sub,map_sub,
        valuation_pull_unramified G d hd Z ιZ hZ A v hf.1 hf.2.1 f x hu b,hb,sub_self]
    · rw [map_sub,deck_pull_pull G A f e b]
      rw [← ha'']
      abel
  · rintro ⟨a',_,ha'⟩
    have hmem : a ∈ (A.push f).ker := by
      rw [hker]
      exact ⟨a',ha'⟩
    exact hmem

end NT0319R3UnitKernel

/-! Norm-index criterion for the unit norm-surjectivity obligation.
This is a generic additive-group calculation with an actual finite quotient. -/
namespace NT0319R3NormIndexCriterion
variable {B : Type*} [AddCommGroup B]

theorem subgroup_eq_ker_of_index
    (n : ℕ) (hn : 0 < n) (q : B →+ ZMod n) (hq : Function.Surjective q)
    (N : AddSubgroup B) (hle : N ≤ q.ker) (hindex : N.index = n) : N = q.ker := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hk : q.ker.index = n := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hq]
    rw [Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (ZMod n)) ≃+ ZMod n).toEquiv]
    rw [Nat.card_eq_fintype_card,ZMod.card]
  apply le_antisymm hle
  apply AddSubgroup.relIndex_eq_one.mp
  have he := AddSubgroup.relIndex_mul_index hle
  rw [hk,hindex] at he
  exact Nat.mul_right_cancel hn (he.trans (one_mul n).symm)

/-- If the norm image has the full expected index and is annihilated by a
surjective valuation reduction of the same cardinality, it equals the kernel
of that reduction. -/
theorem norm_surjective_on_kernel
    {A : Type*} [AddCommGroup A]
    (norm : A →+ B) (n : ℕ) (hn : 0 < n)
    (q : B →+ ZMod n) (hq : Function.Surjective q)
    (hzero : ∀ a, q (norm a) = 0) (hindex : norm.range.index = n) :
    ∀ b, q b = 0 → ∃ a, norm a = b := by
  have he := subgroup_eq_ker_of_index n hn q hq norm.range
    (by rintro _ ⟨a,rfl⟩; exact hzero a) hindex
  intro b hb
  have hmem : b ∈ q.ker := hb
  rw [← he] at hmem
  exact hmem

/-- For an integer-valued map with degree-scaling under norms, every unit
is a norm of a unit once the norm index is the positive degree. -/
theorem integer_unit_norm_surjective
    {A : Type*} [AddCommGroup A]
    (norm : A →+ B) (vA : A →+ ℤ) (vB : B →+ ℤ)
    (hvB : Function.Surjective vB) (n : ℕ) (hn : 0 < n)
    (hnorm : ∀ a, vB (norm a) = n * vA a)
    (hindex : norm.range.index = n) :
    ∀ b, vB b = 0 → ∃ a, vA a = 0 ∧ norm a = b := by
  let q : B →+ ZMod n := (Int.castAddHom (ZMod n)).comp vB
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective z
    obtain ⟨b,hb⟩ := hvB k
    exact ⟨b,by change ((vB b : ℤ) : ZMod n) = z; rw [hb,hk]⟩
  have hz : ∀ a, q (norm a) = 0 := by
    intro a
    change ((vB (norm a) : ℤ) : ZMod n) = 0
    rw [hnorm,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  intro b hb
  obtain ⟨a,ha⟩ := norm_surjective_on_kernel norm n hn q hq hz hindex b (by
    change ((vB b : ℤ) : ZMod n) = 0
    rw [hb,Int.cast_zero])
  refine ⟨a,?_,ha⟩
  have he := hnorm a
  rw [ha,hb] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn.ne')

end NT0319R3NormIndexCriterion

/-! Unramified maps are Galois: the group-theoretic part alone.
The coset right-action and normal-stabilizer constructions are reused from
NT0318R2VerifiedPartial-20261021.lean, originally adapted there from
solutions/Neukirch_ANT_IV_6_Ex8.lean (NT-0321). Attribution preserved.
No profinite-integer classification theorem is needed for this part. -/
namespace NT0319R3UnramifiedGalois
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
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


/-- This part of Ex16 follows directly from the index-one inertia condition. -/
theorem unramified_isGalois
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hu : Unramified G d hd f x) :
    IsGaloisMap G f :=
  galois_of_normal G hX hY f x (stabilizer_normal_of_unramified G d hd f x hu)

end NT0319R3UnramifiedGalois

namespace NT0319R3IntegerHyp18
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R3IntegerValuation NT0319R3UnitKernel NT0319R3NormIndexCriterion
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable {d : G → ZHatModel} {hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ}
variable {A : GModulation G}
variable (q : IntegerValuationData G d hd A)
include q

/-- In a cohomological modulation, a normalized integer valuation determines
the inertia degree of an unramified cover directly from the fiber degree. -/
theorem unramified_inertiaDeg
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hu : Unramified G d hd f x)
    (hcohom : ∀ b : A.obj Y, A.push f (A.pull f b) =
      Nat.card {a : X.carrier // f.1 a = f.1 x} • b) :
    inertiaDeg G d f x = Nat.card {a : X.carrier // f.1 a = f.1 x} := by
  obtain ⟨b,hb⟩ := q.surjective_value Y hY 1
  have he : (inertiaDeg G d f x : ℤ) =
      (Nat.card {a : X.carrier // f.1 a = f.1 x} : ℤ) := by
    calc
      _ = q.value Y hY (A.push f (A.pull f b)) := by
        rw [q.push hX hY f x, q.pull hX hY f x, show ramIdx G d hd f x = 1 from hu,
          one_nsmul,hb]
        simp
      _ = _ := by rw [hcohom,map_nsmul,hb]; simp
  exact_mod_cast he

/-- All unramified unit axioms and the Galois degree bound follow from
this concrete list of graph-checkable obligations. -/
theorem hyp18_of_integer_data
    (Z : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    (h19 : IV_6_ex19.Hyp19 G A)
    (hpull : ∀ {X Y : BSet G}, IsConn G X → IsConn G Y →
      ∀ f : X ⟶ Y, Function.Injective (A.pull f))
    (hfix : ∀ {X Y : BSet G} (f : X ⟶ Y), IsGaloisMap G f →
      ∀ e : ↥(deck G f), (∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n) →
      ∀ a : A.obj X, A.pull (deckMor G f e) a - a = 0 ↔
        ∃ b : A.obj Y, A.pull f b = a)
    (hcohom : ∀ {X Y : BSet G} (f : X ⟶ Y), IsGaloisMap G f →
      ∀ (y : Y.carrier) (b : A.obj Y),
        A.push f (A.pull f b) = Nat.card {a : X.carrier // f.1 a = y} • b) :
    IV_6_ex18.Hyp18 G d hd Z A (q.hom Z ιZ hZ) := by
  constructor
  · intro X Y hX hY f x hu e he
    have hf := NT0319R3UnramifiedGalois.unramified_isGalois G d hd hX hY f x hu
    refine ⟨?_,?_,?_,?_⟩
    · intro b hb hpb
      apply hpull hX hY f
      rw [hpb,map_zero]
    · intro a ha
      constructor
      · intro hfa
        obtain ⟨b,hb⟩ := (hfix f hf e he a).mp hfa
        refine ⟨b,?_,hb⟩
        apply (q.hom_unit_iff Z ιZ hZ Y hY b).mpr
        have hval := (q.hom_unit_iff Z ιZ hZ X hX a).mp ha
        rw [← hb,q.pull hX hY f x,show ramIdx G d hd f x = 1 from hu,one_nsmul] at hval
        exact hval
      · rintro ⟨b,_,hb⟩
        exact (hfix f hf e he a).mpr ⟨b,hb⟩
    · intro a ha
      exact unit_norm_kernel_exact G d hd Z ιZ hZ A (q.hom Z ιZ hZ)
        (q.hom_henselian Z ιZ hZ) h19 f hf x hu e he a ha
    · intro b hb
      let n := Nat.card {a : X.carrier // f.1 a = f.1 x}
      have hn : 0 < n := by
        letI : Nonempty {a : X.carrier // f.1 a = f.1 x} := ⟨⟨x,rfl⟩⟩
        exact Nat.card_pos
      have hfi : inertiaDeg G d f x = n := unramified_inertiaDeg q hX hY f x hu
        (hcohom f hf (f.1 x))
      have hnorm : ∀ a : A.obj X, q.value Y hY (A.push f a) = n * q.value X hX a := by
        intro a
        rw [q.push hX hY f x,hfi]
        simp [nsmul_eq_mul]
      obtain ⟨a,ha,hab⟩ := integer_unit_norm_surjective (A.push f) (q.value X hX)
        (q.value Y hY) (q.surjective_value Y hY) n hn hnorm
        (h19 X Y f hf e he (f.1 x)).1 b ((q.hom_unit_iff Z ιZ hZ Y hY b).mp hb)
      exact ⟨a,(q.hom_unit_iff Z ιZ hZ X hX a).mpr ha,hab⟩
  · intro X Y f hf y b
    exact ⟨A.pull f b,hcohom f hf y b⟩

end NT0319R3IntegerHyp18

end
namespace NT0319R3GraphDescent
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
open NT0318R4FixedPointModulation NT0318R4GraphCycles
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
/- Deck permutation transport copied with attribution from NT0318R5GraphHyp19. -/
noncomputable def deckEquiv {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f)) : Equiv.Perm (Vertices X) where
  toFun := fixedMap (⊥ : Subgroup G) (deckMor G f e)
  invFun := fixedMap (⊥ : Subgroup G) (deckMor G f e⁻¹)
  left_inv x := by apply Subtype.ext; exact e.1.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact e.1.apply_symm_apply x.1

@[simp] theorem deckEquiv_apply {X Y : BSet G} (f : X ⟶ Y)
    (e : ↥(deck G f)) (x : Vertices X) :
    (deckEquiv f e x).1 = e.1 x.1 := rfl

theorem deckEquiv_pow_apply {X Y : BSet G} (f : X ⟶ Y) (e : ↥(deck G f))
    (n : ℕ) (x : Vertices X) :
    ((deckEquiv f e ^ n) x).1 = ((e ^ n).1 : Equiv.Perm X.carrier) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, Subgroup.coe_mul]
    change e.1 (((deckEquiv f e ^ n) x).1) = _
    rw [ih]

theorem cyclic_fiber_orbit {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (e : ↥(deck G f))
    (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n)
    (x y : Vertices X)
    (hxy : fixedMap (⊥ : Subgroup G) f x = fixedMap (⊥ : Subgroup G) f y) :
    ∃ n : ℕ, (deckEquiv f e ^ n) x = y := by
  obtain ⟨ε,hε,hεxy⟩ := hf.2.2 x.1 y.1 (congrArg Subtype.val hxy)
  obtain ⟨n,hn⟩ := he ⟨ε,hε⟩
  refine ⟨n,Subtype.ext ?_⟩
  rw [deckEquiv_pow_apply, ← hn]
  exact hεxy


variable (C : Type u) [AddCommGroup C]
theorem functions_invariant_descends {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (e : ↥(deck G f))
    (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n)
    (a : (functions C).obj X)
    (ha : (functions C).pull (deckMor G f e) a = a) :
    ∃ b : (functions C).obj Y, (functions C).pull f b = a := by
  have hq : Function.Surjective (fixedMap (⊥ : Subgroup G) f) := by
    intro y
    obtain ⟨x,hx⟩ := IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f y.1
    exact ⟨⟨x,by intro g hg; rw [Subgroup.mem_bot.mp hg]; exact one_smul _ _⟩,
      Subtype.ext hx⟩
  obtain ⟨b,hb⟩ := NT0318R4FiberExactness.invariant_descends
    (fixedMap (⊥ : Subgroup G) f) hq (deckEquiv f e)
    (cyclic_fiber_orbit f hf e he) a (fun x => congrFun ha x)
  exact ⟨b,funext hb⟩

theorem graph_invariant_descends (s t : G) {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (e : ↥(deck G f))
    (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n)
    (a : (modulation C s t).obj X) :
    (modulation C s t).pull (deckMor G f e) a - a = 0 ↔
      ∃ b : (modulation C s t).obj Y, (modulation C s t).pull f b = a := by
  constructor
  · intro ha
    have hh := congrArg Subtype.val (sub_eq_zero.mp ha)
    obtain ⟨b₁,h₁⟩ := functions_invariant_descends C f hf e he a.1.1
      (congrArg Prod.fst hh)
    obtain ⟨b₂,h₂⟩ := functions_invariant_descends C f hf e he a.1.2
      (congrArg Prod.snd hh)
    let b := (b₁,b₂)
    have hb : (boundary C s t).app Y b = 0 := by
      apply functions_pull_injective C f
        (IV_6_ex20.connectedMap_surjective G hf.1 hf.2.1 f)
      have hn := DFunLike.congr_fun ((boundary C s t).natural_pull f) b
      change (boundary C s t).app X
        ((functions C).pull f b₁,(functions C).pull f b₂) =
        (functions C).pull f ((boundary C s t).app Y b) at hn
      rw [h₁,h₂] at hn
      change (boundary C s t).app X a.1 = _ at hn
      rw [a.2] at hn
      rw [map_zero]
      exact hn.symm
    refine ⟨⟨b,hb⟩,Subtype.ext (Prod.ext h₁ h₂)⟩
  · rintro ⟨b,rfl⟩
    apply sub_eq_zero.mpr
    apply Subtype.ext
    apply Prod.ext <;> funext x
    · change b.1.1 (fixedMap (⊥ : Subgroup G) f
        (fixedMap (⊥ : Subgroup G) (deckMor G f e) x)) =
        b.1.1 (fixedMap (⊥ : Subgroup G) f x)
      exact congrArg _ (show fixedMap (⊥ : Subgroup G) f
        (fixedMap (⊥ : Subgroup G) (deckMor G f e) x) =
          fixedMap (⊥ : Subgroup G) f x from Subtype.ext (e.2.2 x.1))
    · change b.1.2 (fixedMap (⊥ : Subgroup G) f
        (fixedMap (⊥ : Subgroup G) (deckMor G f e) x)) =
        b.1.2 (fixedMap (⊥ : Subgroup G) f x)
      exact congrArg _ (show fixedMap (⊥ : Subgroup G) f
        (fixedMap (⊥ : Subgroup G) (deckMor G f e) x) =
          fixedMap (⊥ : Subgroup G) f x from Subtype.ext (e.2.2 x.1))
end NT0319R3GraphDescent

namespace NT0319R3GraphValuedBase
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0318R5A5GraphModel NT0318R5A5DegreeComparison NT0318R5ValuationNaturality
open NT0318R5NormalizedWeight NT0318R5GraphHyp19 NT0318R4GraphCycles
open NT0318R4FixedPointModulation
open NT0319R3IntegerValuation
noncomputable section
local instance : TopologicalSpace NT0318R5A5Generators.A5 := ⊥
local instance : DiscreteTopology NT0318R5A5Generators.A5 := ⟨rfl⟩
attribute [local instance] Classical.propDecidable

theorem fiber_card_constant {X Y : BSet G} (hY : IsConn G Y)
    (f : X ⟶ Y) (y z : Y.carrier) :
    Nat.card {x : X.carrier // f.1 x = y} = Nat.card {x : X.carrier // f.1 x = z} := by
  obtain ⟨g,hg⟩ := hY.2 y z
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨g • x.1,by rw [f.2,x.2,hg]⟩
    invFun := fun x => ⟨g⁻¹ • x.1,by rw [f.2,x.2,← hg,inv_smul_smul]⟩
    left_inv := fun x => Subtype.ext (inv_smul_smul _ _)
    right_inv := fun x => Subtype.ext (smul_inv_smul _ _)
  }

theorem fiber_card_filter {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (y : Vertices Y) :
    (Finset.univ.filter (fun a : Vertices X => fixedMap (⊥ : Subgroup G) f a = y)).card =
      ramIdx G d d_hom f x * inertiaDeg G d f x := by
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,
    Nat.card_congr (vertexFiberEquiv f y)]
  rw [fiber_card_constant hY f y.1 (f.1 x)]
  rw [Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.fiber_card_eq_stabilizer_relIndex G f hX]
  exact NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d d_hom f x

theorem integerValuation_pull {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (x : X.carrier)
    (b : A.obj Y) :
    integerValuation X hX (A.pull f b) = ramIdx G d d_hom f x • integerValuation Y hY b := by
  apply mul_left_cancel₀ (show (DegreeModulation.absoluteDegree G d x : ℤ) ≠ 0 from
    by exact_mod_cast degree_ne_zero X hX x)
  rw [integerValuation_spec]
  change weight X (A.pull f b) = _
  rw [weight_pull f _ (fiber_card_filter hX hY f x),nsmul_eq_mul]
  have hw : weight Y b = (DegreeModulation.absoluteDegree G d (f.1 x) : ℤ) *
      integerValuation Y hY b := (integerValuation_spec Y hY (f.1 x) b).symm
  rw [hw,degree_tower f x,nsmul_eq_mul]
  push_cast
  ring

noncomputable def integerData : IntegerValuationData G d d_hom A where
  value := integerValuation
  surjective_value := integerValuation_surjective
  pull := integerValuation_pull
  push := integerValuation_push

variable (Z : GModulation G)
  (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
  (hZ : IV_6_ex15.IsZHatMod G d d_hom Z ιZ)

noncomputable def valuation : GModulationHom G A Z := integerData.hom Z ιZ hZ

theorem henselian : IV_6_ex17.IsHenselianVal G d d_hom Z ιZ hZ A (valuation Z ιZ hZ) :=
  integerData.hom_henselian Z ιZ hZ

theorem hyp18 : IV_6_ex18.Hyp18 G d d_hom Z A (valuation Z ιZ hZ) := by
  apply NT0319R3IntegerHyp18.hyp18_of_integer_data integerData Z ιZ hZ
    NT0318R5A5GraphModel.hyp19
  · intro X Y hX hY f
    exact NT0318R4GraphCycles.pull_injective ZLift s t f
      (connectedMap_surjective G hX hY f)
  · intro X Y f hf e he a
    exact NT0319R3GraphDescent.graph_invariant_descends ZLift s t f hf e he a
  · intro X Y f hf y b
    obtain ⟨x,hx⟩ := connectedMap_surjective G hf.1 hf.2.1 f y
    rw [← hx]
    exact graph_push_pull ZLift s t f _ (by
      intro z
      rw [fiber_card_filter hf.1 hf.2.1 f x z,
        Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.fiber_card_eq_stabilizer_relIndex G f hf.1,
        NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d d_hom f x]) b

end
end NT0319R3GraphValuedBase

end NT0319CounterexampleGraph

/- Actual pi-ab, completion, and fixed-point augmentation, from NT0319 R3. -/
section NT0319CounterexampleAugmentation

/-! Conditional obstruction layer. The graph base above and the Zmod
construction below discharge all of this layer's premises in the final
unconditional counterexample theorem. -/

/- Inlined with attribution from Common/ClassField/TransferLaws.lean. -/
section NT0319ConstructionInline0

/-! Functorial laws needed to assemble the concrete stabilizer abelianizations
into the covariant part of the fundamental-group modulation. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {H K L : Type*} [Group H] [Group K] [Group L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup L]

@[simp] theorem topAbelianizationMap_mk (f : H →* K) (hf : Continuous f) (x : H) :
    topAbelianizationMap f hf (QuotientGroup.mk x) = QuotientGroup.mk (f x) := rfl

@[simp] theorem topAbelianizationMap_id :
    topAbelianizationMap (MonoidHom.id H) continuous_id =
      MonoidHom.id (TopologicalAbelianization H) := by
  ext x
  rfl

theorem topAbelianizationMap_comp (f : H →* K) (hf : Continuous f)
    (g : K →* L) (hg : Continuous g) :
    topAbelianizationMap (g.comp f) (hg.comp hf) =
      (topAbelianizationMap g hg).comp (topAbelianizationMap f hf) := by
  ext x
  rfl

/-- Inner conjugation vanishes in the topological abelianization. This
ensures that changing a representative of a pointed orbit is harmless. -/
theorem topAbelianization_mk_conj (a b : H) :
    (QuotientGroup.mk (a * b * a⁻¹) : TopologicalAbelianization H) =
      QuotientGroup.mk b := by
  change (QuotientGroup.mk' ((commutator H).topologicalClosure))
      (a * b * a⁻¹) = _
  simp only [map_mul, map_inv]
  simp [mul_comm, mul_left_comm]

theorem topAbelianizationMap_continuous (f : H →* K) (hf : Continuous f) :
    Continuous (topAbelianizationMap f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp hf

theorem topAbelianizationLift_continuous {B : Type*} [CommGroup B]
    [TopologicalSpace B] [T1Space B] (f : H →* B) (hf : Continuous f) :
    Continuous (topAbelianizationLift f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact hf

/-- A continuous group equivalence with continuous inverse induces the
corresponding equivalence of topological abelianizations. -/
noncomputable def topAbelianizationEquiv (e : H ≃* K)
    (he : Continuous e) (he' : Continuous e.symm) :
    TopologicalAbelianization H ≃* TopologicalAbelianization K where
  toFun := topAbelianizationMap e.toMonoidHom he
  invFun := topAbelianizationMap e.symm.toMonoidHom he'
  left_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
  right_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
  map_mul' := (topAbelianizationMap e.toMonoidHom he).map_mul

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp] theorem orbitTopAbelianizationPush_self (U : Subgroup G) :
    orbitTopAbelianizationPush G U U le_rfl =
      MonoidHom.id (TopologicalAbelianization U) := by
  ext x
  rfl

theorem orbitTopAbelianizationPush_comp (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V) :
    (orbitTopAbelianizationPush G U V hVU).comp
        (orbitTopAbelianizationPush G V W hWV) =
      orbitTopAbelianizationPush G U W (hWV.trans hVU) := by
  ext x
  rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline0

/- Inlined with attribution from Common/ClassField/OrbitAbelianization.lean. -/
section NT0319ConstructionInline1

/-! The object part of the fundamental-group abelianization modulation.
For a finite continuous G-set, take the finite product of the topological
abelianizations of stabilizers of chosen orbit representatives. This is an
actual group construction; no modulation or structure equations are inputs. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev orbitIndex (X : BSet G) := MulAction.orbitRel.Quotient G X.carrier

noncomputable def orbitRepresentative (X : BSet G) (o : orbitIndex G X) : X.carrier :=
  Quotient.out o

/-- The orbit map induced by an equivariant map of finite G-sets. -/
def orbitIndexMap {X Y : BSet G} (f : X ⟶ Y) : orbitIndex G X → orbitIndex G Y :=
  Quotient.map f.1 (by
    intro a b hab
    obtain ⟨g, hg⟩ := hab
    exact ⟨g, (f.2 g b).symm.trans (congrArg f.1 hg)⟩)

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_mk {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    orbitIndexMap G f (Quotient.mk _ x) = Quotient.mk _ (f.1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem orbitIndexMap_id (X : BSet G) :
    orbitIndexMap G (𝟙 X) = id := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitIndexMap_comp {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    orbitIndexMap G (f ≫ g) = orbitIndexMap G g ∘ orbitIndexMap G f := by
  funext o
  induction o using Quotient.inductionOn with | h x => rfl

omit [IsTopologicalGroup G] in
theorem orbitRepresentative_map_related {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    MulAction.orbitRel G Y.carrier
      (f.1 (orbitRepresentative G X o))
      (orbitRepresentative G Y (orbitIndexMap G f o)) := by
  apply Quotient.exact
  change Quotient.mk _ (f.1 (Quotient.out o)) =
    Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
  rw [Quotient.out_eq]
  change orbitIndexMap G f (Quotient.mk _ (Quotient.out o)) = _
  rw [Quotient.out_eq]

/-- Finite products and sums coincide here, since the underlying G-set is finite. -/
abbrev orbitAbelianization (X : BSet G) :=
  ∀ o : orbitIndex G X,
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o)))

noncomputable def orbitAbelianizationObj (X : BSet G) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (orbitAbelianization G X)

omit [IsTopologicalGroup G] in
theorem orbitIndex_subsingleton (X : BSet G) (hX : IsConn G X) :
    Subsingleton (orbitIndex G X) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply Quotient.sound
      obtain ⟨g, hg⟩ := hX.2 b a
      exact ⟨g, hg⟩

/-- On a connected object, evaluation identifies the product with its sole
stabilizer abelianization. Identifying this representative with any chosen
point is a separate conjugation construction. -/
noncomputable def connectedOrbitEvaluation (X : BSet G) (hX : IsConn G X)
    (o : orbitIndex G X) :
    orbitAbelianization G X ≃+
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G X o))) := by
  letI := orbitIndex_subsingleton G X hX
  letI : Unique (orbitIndex G X) := ⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩
  exact AddEquiv.piUnique (fun o =>
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o))))

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline1

/- Inlined with attribution from Common/ClassField/OrbitDecomposition.lean. -/
section NT0319ConstructionInline2

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

theorem orbitIndexMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) : Function.Injective (orbitIndexMap G f) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply Quotient.sound
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact ⟨g, hf ((f.2 g b).trans hg)⟩

theorem orbitIndexMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Function.Surjective (orbitIndexMap G f) := by
  intro o
  induction o using Quotient.inductionOn with | h y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- Disjoint invariant subobjects induce disjoint sets of orbits. -/
theorem orbitIndexMap_disjoint {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (a : orbitIndex G X) (b : orbitIndex G Y) :
    orbitIndexMap G i a ≠ orbitIndexMap G j b := by
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨g, hg⟩ := Quotient.exact hab
      exact h.2.2.2 a (g • b) ((j.2 g b).trans hg).symm

/-- Every orbit of a disjoint union comes from one of its two summands. -/
theorem orbitIndexMap_cover {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (o : orbitIndex G Z) :
    (∃ a, orbitIndexMap G i a = o) ∨ (∃ b, orbitIndexMap G j b = o) := by
  induction o using Quotient.inductionOn with | h z =>
    obtain (⟨x, rfl⟩ | ⟨y, rfl⟩) := h.2.2.1 z
    · exact Or.inl ⟨Quotient.mk _ x, rfl⟩
    · exact Or.inr ⟨Quotient.mk _ y, rfl⟩

/-- An equivariant injection preserves the stabilizer exactly. -/
theorem stabilizer_eq_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    MulAction.stabilizer G (f.1 x) = MulAction.stabilizer G x := by
  ext g
  change g • f.1 x = f.1 x ↔ g • x = x
  rw [← f.2]
  exact hf.eq_iff

/-- The orbit set of a disjoint union is the disjoint union of orbit sets. -/
noncomputable def orbitIndexDisjointUnionEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    orbitIndex G X ⊕ orbitIndex G Y ≃ orbitIndex G Z :=
  Equiv.ofBijective (Sum.elim (orbitIndexMap G i) (orbitIndexMap G j)) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (orbitIndexMap_injective G i h.1 hab)
        | inr b => exact False.elim (orbitIndexMap_disjoint G i j h a b hab)
      | inr a =>
        cases b with
        | inl b => exact False.elim (orbitIndexMap_disjoint G i j h b a hab.symm)
        | inr b => exact congrArg Sum.inr (orbitIndexMap_injective G j h.2.1 hab)
    · intro z
      obtain (⟨a, ha⟩ | ⟨b, hb⟩) := orbitIndexMap_cover G i j h z
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline2

/- Inlined with attribution from Common/ClassField/OrbitFiberDecomposition.lean. -/
section NT0319ConstructionInline3

/-! Orbit decompositions used to construct the Mackey maps on stabilizer
abelianizations. A fiber over a point carries its actual stabilizer action. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

abbrev pointFiber {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :=
  {x : X.carrier // f.1 x = y}

instance pointFiberAction {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction (MulAction.stabilizer G y) (pointFiber G f y) where
  smul s x := ⟨s.1 • x.1, by rw [f.2, x.2]; exact s.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul s t x := Subtype.ext (mul_smul s.1 t.1 x.1)

/-- Inclusion of the fiber induces an injection of stabilizer orbits into
the ambient group orbits. -/
def pointFiberOrbitMap {X Y : BSet G} (f : X ⟶ Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) →
      orbitIndex G X :=
  Quotient.map Subtype.val (by
    rintro a b ⟨s, hs⟩
    exact ⟨s.1, congrArg Subtype.val hs⟩)

theorem pointFiberOrbitMap_injective {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) : Function.Injective (pointFiberOrbitMap G f y) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      obtain ⟨s, hs⟩ := Quotient.exact hab
      change s • b.1 = a.1 at hs
      have hy : s • y = y := by
        calc
          s • y = s • f.1 b.1 := congrArg (s • ·) b.2.symm
          _ = f.1 (s • b.1) := (f.2 s b.1).symm
          _ = f.1 a.1 := congrArg f.1 hs
          _ = y := a.2
      apply Quotient.sound
      exact ⟨⟨s, hy⟩, Subtype.ext hs⟩

theorem pointFiberOrbitMap_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    Function.Surjective (pointFiberOrbitMap G f y) := by
  intro o
  induction o using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := hY.2 (f.1 x) y
    refine ⟨Quotient.mk _ ⟨s • x, (f.2 s x).trans hs⟩, ?_⟩
    apply Quotient.sound
    exact ⟨s, rfl⟩

theorem pointFiberOrbitMap_over {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier)
    (o : MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y)) :
    orbitIndexMap G f (pointFiberOrbitMap G f y o) = Quotient.mk _ y := by
  induction o using Quotient.inductionOn with | h x =>
    exact congrArg (Quotient.mk _) x.2

/-- Without connectedness, the same fiber orbits are exactly the ambient
orbits whose image is the orbit of the chosen target point. -/
noncomputable def pointFiberOrbitEquivOver {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      {o : orbitIndex G X // orbitIndexMap G f o = Quotient.mk _ y} :=
  Equiv.ofBijective
    (fun o => ⟨pointFiberOrbitMap G f y o, pointFiberOrbitMap_over G f y o⟩) (by
      constructor
      · intro a b hab
        exact pointFiberOrbitMap_injective G f y (congrArg Subtype.val hab)
      · rintro ⟨o, ho⟩
        induction o using Quotient.inductionOn with | h x =>
          obtain ⟨s, hs⟩ := Quotient.exact ho
          change s • y = f.1 x at hs
          have hx : f.1 (s⁻¹ • x) = y := by
            rw [f.2, ← hs, inv_smul_smul]
          refine ⟨Quotient.mk _ ⟨s⁻¹ • x, hx⟩, ?_⟩
          apply Subtype.ext
          apply Quotient.sound
          exact ⟨s⁻¹, rfl⟩)

/-- Over a connected target, every ambient orbit meets the chosen fiber,
and its intersection is exactly one orbit under the point stabilizer. -/
noncomputable def pointFiberOrbitEquiv {X Y : BSet G} (f : X ⟶ Y)
    (hY : IsConn G Y) (y : Y.carrier) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) (pointFiber G f y) ≃
      orbitIndex G X :=
  Equiv.ofBijective (pointFiberOrbitMap G f y)
    ⟨pointFiberOrbitMap_injective G f y, pointFiberOrbitMap_surjective G f hY y⟩

/-- A cartesian square identifies the fibers of its horizontal maps. -/
noncomputable def cartesianPointFiberEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier) :
    pointFiber G f' y ≃ pointFiber G f (g.1 y) :=
  Equiv.ofBijective (fun w => ⟨g'.1 w.1, by rw [h.1, w.2]⟩) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a.1) y (by rw [h.1, a.2])
      exact (hu a.1 ⟨rfl, a.2⟩).trans
        (hu b.1 ⟨(congrArg Subtype.val hab).symm, b.2⟩).symm
    · intro a
      obtain ⟨w, hw, _⟩ := h.2 a.1 y a.2
      exact ⟨⟨w, hw.2⟩, Subtype.ext hw.1⟩)

@[simp] theorem cartesianPointFiberEquiv_apply {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (w : pointFiber G f' y) :
    (cartesianPointFiberEquiv G g' f' f g h y w).1 = g'.1 w.1 := rfl

/-- The fiber identification respects the stabilizer action through the
inclusion induced by the vertical map. -/
theorem cartesianPointFiberEquiv_smul {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (y : Y'.carrier)
    (s : MulAction.stabilizer G y) (w : pointFiber G f' y) :
    cartesianPointFiberEquiv G g' f' f g h y (s • w) =
      (⟨s.1, (g.2 s.1 y).symm.trans (congrArg g.1 s.2)⟩ :
        MulAction.stabilizer G (g.1 y)) •
        cartesianPointFiberEquiv G g' f' f g h y w := by
  apply Subtype.ext
  exact g'.2 s.1 w.1

/-- In a cartesian square the stabilizer is the intersection of the two
projected stabilizers, as required for the double-coset transfer formula. -/
theorem cartesian_stabilizer_eq_inf {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (w : X'.carrier) :
    MulAction.stabilizer G w =
      MulAction.stabilizer G (g'.1 w) ⊓ MulAction.stabilizer G (f'.1 w) := by
  ext s
  change s • w = w ↔ s • g'.1 w = g'.1 w ∧ s • f'.1 w = f'.1 w
  constructor
  · intro hs
    exact ⟨(g'.2 s w).symm.trans (congrArg g'.1 hs),
      (f'.2 s w).symm.trans (congrArg f'.1 hs)⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨v, hv, hu⟩ := h.2 (g'.1 w) (f'.1 w) (h.1 w)
    exact (hu (s • w) ⟨(g'.2 s w).trans ha, (f'.2 s w).trans hb⟩).trans
      (hu w ⟨rfl, rfl⟩).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline3

/- Inlined with attribution from Common/ClassField/ConnectedFiberCosets.lean. -/
section NT0319ConstructionInline4

/-! The fiber of a map from a connected finite G-set is the actual coset
space of its source stabilizer inside the target point stabilizer. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

def connectedFiberCosetMap {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) →
      pointFiber G f (f.1 x) :=
  Quotient.lift (fun s => ⟨s.1 • x, (f.2 s.1 x).trans s.2⟩) (by
    intro a b hab
    apply Subtype.ext
    have hm := QuotientGroup.eq.mp (Quotient.sound hab :
      (QuotientGroup.mk a : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) =
      QuotientGroup.mk b)
    change (a.1⁻¹ * b.1) • x = x at hm
    have hh := congrArg (a.1 • ·) hm
    simpa only [mul_smul, smul_inv_smul] using hh.symm)

theorem connectedFiberCosetMap_injective {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    Function.Injective (connectedFiberCosetMap G f x) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply QuotientGroup.eq.mpr
      change (a.1⁻¹ * b.1) • x = x
      have hh : a.1 • x = b.1 • x := congrArg Subtype.val hab
      rw [mul_smul, ← hh, inv_smul_smul]

theorem connectedFiberCosetMap_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    Function.Surjective (connectedFiberCosetMap G f x) := by
  intro z
  obtain ⟨s, hs⟩ := hX.2 x z.1
  have hy : s • f.1 x = f.1 x :=
    (f.2 s x).symm.trans ((congrArg f.1 hs).trans z.2)
  exact ⟨QuotientGroup.mk ⟨s, hy⟩, Subtype.ext hs⟩

noncomputable def connectedFiberCosetEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) ≃
      pointFiber G f (f.1 x) :=
  Equiv.ofBijective (connectedFiberCosetMap G f x)
    ⟨connectedFiberCosetMap_injective G f x, connectedFiberCosetMap_surjective G f hX x⟩

theorem connectedFiberCosetEquiv_smul {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (s : MulAction.stabilizer G (f.1 x))
    (q : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) :
    connectedFiberCosetEquiv G f hX x (s • q) =
      s • connectedFiberCosetEquiv G f hX x q := by
  induction q using Quotient.inductionOn with | h a =>
    apply Subtype.ext
    exact mul_smul s.1 a.1 x

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline4

/- Inlined with attribution from Common/ClassField/OrbitAbelianizationConj.lean. -/
section NT0319ConstructionInline5

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Conjugation identifies the abelianized stabilizers of points in one
orbit; the group element is extracted from the orbit relation. -/
noncomputable def pointConjEquiv {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) ≃+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G y)) := by
  let σ : G := Classical.choose hxy
  have hσ : σ • y = x := Classical.choose_spec hxy
  let e := (MulAction.stabilizerEquivStabilizer hσ.symm).symm
  have he : Continuous e := by
    change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
      (⟨σ⁻¹ * a.1 * σ, _⟩ : ↥(MulAction.stabilizer G y)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hes : Continuous e.symm := by
    change Continuous (fun a : ↥(MulAction.stabilizer G y) =>
      (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G x)))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact (topAbelianizationEquiv e he hes).toAdditive

theorem pointConjEquiv_apply_mk {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (a : ↥(MulAction.stabilizer G x)) :
    pointConjEquiv G x y hxy (QuotientGroup.mk a) =
      QuotientGroup.mk
        ((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm a) := by
  rfl

theorem pointConjEquiv_refl {X : BSet G} (x : X.carrier)
    (hxx : MulAction.orbitRel G X.carrier x x) :
    pointConjEquiv G x x hxx = AddEquiv.refl _ := by
  apply AddEquiv.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    rw [pointConjEquiv_apply_mk]
    let σ := Classical.choose hxx
    have hσ : σ • x = x := Classical.choose_spec hxx
    have hs : σ ∈ MulAction.stabilizer G x := hσ
    have he : (MulAction.stabilizerEquivStabilizer
        (Classical.choose_spec hxx).symm).symm a =
        (⟨σ⁻¹, by simpa using hs⟩ : ↥(MulAction.stabilizer G x)) * a *
          ⟨σ, hs⟩ := by
      apply Subtype.ext
      simp [MulAction.stabilizerEquivStabilizer_symm_apply, σ]
    rw [he]
    have hinv : (⟨σ, hs⟩ : ↥(MulAction.stabilizer G x)) =
        (⟨σ⁻¹, by simpa using hs⟩ : ↥(MulAction.stabilizer G x))⁻¹ := by
      apply Subtype.ext
      simp
    rw [hinv]
    exact topAbelianization_mk_conj (⟨σ⁻¹, by simpa using hs⟩ :
      ↥(MulAction.stabilizer G x)) a

theorem pointConjEquiv_trans {X : BSet G} (x y z : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (hyz : MulAction.orbitRel G X.carrier y z)
    (hxz : MulAction.orbitRel G X.carrier x z) :
    (pointConjEquiv G x y hxy).trans (pointConjEquiv G y z hyz) =
      pointConjEquiv G x z hxz := by
  apply AddEquiv.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointConjEquiv G y z hyz (pointConjEquiv G x y hxy
      (QuotientGroup.mk a)) = pointConjEquiv G x z hxz (QuotientGroup.mk a)
    rw [pointConjEquiv_apply_mk, pointConjEquiv_apply_mk,
      pointConjEquiv_apply_mk]
    let σ := Classical.choose hxy
    let τ := Classical.choose hyz
    let υ := Classical.choose hxz
    have hσ : σ • y = x := Classical.choose_spec hxy
    have hτ : τ • z = y := Classical.choose_spec hyz
    have hυ : υ • z = x := Classical.choose_spec hxz
    have hk : υ⁻¹ * (σ * τ) ∈ MulAction.stabilizer G z := by
      change (υ⁻¹ * (σ * τ)) • z = z
      rw [mul_smul, mul_smul, hτ, hσ, ← hυ]
      exact inv_smul_smul υ z
    let k : ↥(MulAction.stabilizer G z) := ⟨υ⁻¹ * (σ * τ), hk⟩
    let b : ↥(MulAction.stabilizer G z) :=
      (MulAction.stabilizerEquivStabilizer hυ.symm).symm a
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm
        ((MulAction.stabilizerEquivStabilizer hσ.symm).symm a) = k⁻¹ * b * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, b]
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * b * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G z)) = QuotientGroup.mk b
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ b

theorem pointConjEquiv_choice {X : BSet G} (x y : X.carrier)
    (h h' : MulAction.orbitRel G X.carrier x y) :
    pointConjEquiv G x y h = pointConjEquiv G x y h' := by
  have hyy : MulAction.orbitRel G X.carrier y y := ⟨1, by simp⟩
  have ht := pointConjEquiv_trans G x y y h hyy h'
  rw [pointConjEquiv_refl] at ht

/-- The constructed orbit product identifies with the topological
abelianization of the stabilizer at any point of a connected object. -/
noncomputable def connectedPointEvaluation (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) :
    orbitAbelianization G X ≃+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) := by
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hr : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  exact (connectedOrbitEvaluation G X hX o).trans
    (pointConjEquiv G r x hr)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline5

/- Inlined with attribution from Common/ClassField/FiniteOrbitPush.lean. -/
section NT0319ConstructionInline6

/-! Finite sums along a map of index sets, used to assemble the covariant
maps on orbitwise stabilizer abelianizations. -/
namespace LeanNTBench.ClassField
open scoped BigOperators

noncomputable def finiteDependentPush {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (p : ∀ i, A i →+ B (f i)) :
    (∀ i, A i) →+ ∀ j, B j := by
  classical
  exact
    { toFun := fun a j => ∑ i, if h : f i = j then h ▸ p i (a i) else 0
      map_zero' := by
        funext j
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with h
        · subst j; exact map_zero _
        · rfl
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · subst j; exact map_add _ _ _
        · simp }

theorem finiteDependentPush_at_of_injective {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (hf : Function.Injective f)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (i : I) :
    finiteDependentPush A B f p a (f i) = p i (a i) := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact dif_neg (fun h => hji (hf h))
  · simp

theorem finiteDependentPush_eq_zero {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (j : J)
    (h : ∀ i, f i ≠ j) : finiteDependentPush A B f p a j = 0 := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  exact dif_neg (h i)

theorem finiteDependentPush_congr {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f g : I → J)
    {p : ∀ i, A i →+ B (f i)} {q : ∀ i, A i →+ B (g i)}
    (h : f = g) (hp : HEq p q) :
    finiteDependentPush A B f p = finiteDependentPush A B g q := by
  subst g
  cases hp
  rfl

theorem finiteDependentPush_comp {I J K : Type*} [Fintype I] [Fintype J]
    (A : I → Type*) (B : J → Type*) (C : K → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ j, AddCommMonoid (B j)] [∀ k, AddCommMonoid (C k)]
    (f : I → J) (g : J → K) (p : ∀ i, A i →+ B (f i)) (q : ∀ j, B j →+ C (g j)) :
    (finiteDependentPush B C g q).comp (finiteDependentPush A B f p) =
      finiteDependentPush A C (g ∘ f) (fun i => (q (f i)).comp (p i)) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext k
  simp only [finiteDependentPush, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Function.comp_apply]
  have hs (j : J) :
      (if h : g j = k then h ▸ q j (∑ i, if h : f i = j then h ▸ p i (a i) else 0) else 0) =
      ∑ i, if h : g j = k then h ▸ q j (if h : f i = j then h ▸ p i (a i) else 0) else 0 := by
    split_ifs with h
    · subst k; exact map_sum _ _ _
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · by_cases h : g (f i) = k
    · subst k
      simp only
      rfl
    · simp [h]
  · intro j _ hji
    by_cases h : g j = k
    · subst k; simp [Ne.symm hji]
    · simp [h]
  · simp

end LeanNTBench.ClassField

end NT0319ConstructionInline6

/- Inlined with attribution from Common/ClassField/OrbitAbelianizationMaps.lean. -/
section NT0319ConstructionInline7

/-! Component maps for the actual orbitwise stabilizer abelianizations. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Inclusion of stabilizers along an equivariant map, before changing orbit
representatives. -/
noncomputable def pointAbelianizationPush {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x))) :=
  (orbitTopAbelianizationPush G _ _ (stabilizer_le_map G f x)).toAdditive


/-- Transfer along the actual inclusion of point stabilizers. -/
noncomputable def pointAbelianizationPull {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x))) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) :=
  (orbitTopAbelianizationPull G _ _ (stabilizer_le_map G f x)
    (Y.cont (f.1 x)) (X.cont x)).toAdditive


/-- Push on one orbit, expressed at the chosen representatives. -/
noncomputable def orbitComponentPush {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (orbitRepresentative G X o))) →+
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G Y (orbitIndexMap G f o)))) :=
  (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).toAddMonoidHom.comp
    (pointAbelianizationPush G f (orbitRepresentative G X o))

/-- Pull on one orbit uses transfer after the change of representative. -/
noncomputable def orbitComponentPull {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) :
    Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G Y (orbitIndexMap G f o)))) →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (orbitRepresentative G X o))) :=
  (pointAbelianizationPull G f (orbitRepresentative G X o)).comp
    (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm.toAddMonoidHom

/-- The actual contravariant homomorphism on the product over orbits. -/
noncomputable def orbitAbelianizationPull {X Y : BSet G} (f : X ⟶ Y) :
    orbitAbelianization G Y →+ orbitAbelianization G X where
  toFun a o := orbitComponentPull G f o (a (orbitIndexMap G f o))
  map_zero' := by funext o; exact map_zero (orbitComponentPull G f o)
  map_add' a b := by funext o; exact map_add (orbitComponentPull G f o) _ _

/-- The covariant homomorphism adds the contributions of all source orbits
mapping into a fixed target orbit. -/
noncomputable def orbitAbelianizationPush {X Y : BSet G} (f : X ⟶ Y) :
    orbitAbelianization G X →+ orbitAbelianization G Y := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  exact finiteDependentPush
    (fun o : orbitIndex G X => Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o))))
    (fun o : orbitIndex G Y => Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G Y o))))
    (orbitIndexMap G f) (orbitComponentPush G f)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline7

/- Inlined with attribution from Common/ClassField/OrbitConjugationNaturality.lean. -/
section NT0319ConstructionInline8

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointAbelianizationPush_conj {X Y : BSet G} (f : X ⟶ Y)
    (x y : X.carrier) (hxy : MulAction.orbitRel G X.carrier x y)
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)) :
    (pointAbelianizationPush G f y).comp
        (pointConjEquiv G x y hxy).toAddMonoidHom =
      (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom.comp
        (pointAbelianizationPush G f x) := by
  apply AddMonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointAbelianizationPush G f y
      (pointConjEquiv G x y hxy (QuotientGroup.mk a)) =
      pointConjEquiv G (f.1 x) (f.1 y) hfy
        (pointAbelianizationPush G f x (QuotientGroup.mk a))
    rw [pointConjEquiv_apply_mk]
    change (QuotientGroup.mk
      (⟨_, (stabilizer_le_map G f y)
        (((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm a).2)⟩ :
        ↥(MulAction.stabilizer G (f.1 y)))) =
      pointConjEquiv G (f.1 x) (f.1 y) hfy
        (QuotientGroup.mk (⟨_, (stabilizer_le_map G f x) a.2⟩ :
          ↥(MulAction.stabilizer G (f.1 x))))
    rw [pointConjEquiv_apply_mk]
    let σ := Classical.choose hxy
    let τ := Classical.choose hfy
    have hσ : σ • y = x := Classical.choose_spec hxy
    have hτ : τ • f.1 y = f.1 x := Classical.choose_spec hfy
    have hk : τ⁻¹ * σ ∈ MulAction.stabilizer G (f.1 y) := by
      change (τ⁻¹ * σ) • f.1 y = f.1 y
      rw [mul_smul, ← f.2, hσ, ← hτ]
      exact inv_smul_smul τ (f.1 y)
    let k : ↥(MulAction.stabilizer G (f.1 y)) := ⟨τ⁻¹ * σ, hk⟩
    let b : ↥(MulAction.stabilizer G (f.1 y)) :=
      (MulAction.stabilizerEquivStabilizer hτ.symm).symm
        ⟨a.1, (stabilizer_le_map G f x) a.2⟩
    have he : (⟨_, (stabilizer_le_map G f y)
        (((MulAction.stabilizerEquivStabilizer hσ.symm).symm a).2)⟩ :
          ↥(MulAction.stabilizer G (f.1 y))) =
        k⁻¹ * b * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, b, MulAut.conj]
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * b * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 y))) = QuotientGroup.mk b
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ b

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline8

/- Inlined with attribution from Common/ClassField/TransferComposition.lean. -/
section NT0319ConstructionInline9

/-! Identity and functoriality laws for the transfer used in the
topological abelianization modulation. -/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {K B C : Type*} [Group K] [CommGroup B] [CommGroup C]

/-- Transfer to the whole group is the original homomorphism. -/
theorem transfer_top (φ : (⊤ : Subgroup K) →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, Subgroup.mem_top g⟩ := by
  classical
  letI : (⊤ : Subgroup K).FiniteIndex := inferInstance
  letI : Subsingleton (K ⧸ (⊤ : Subgroup K)) := QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ (⊤ : Subgroup K)) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : (⊤ : Subgroup K).LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
  simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup K))⁻¹ *
      ⟨g, Subgroup.mem_top g⟩ * ⟨a, Subgroup.mem_top a⟩ =
      ⟨a⁻¹ * (g * a), Subgroup.mem_top _⟩ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

/-- Postcomposition with a homomorphism of commutative groups commutes with transfer. -/
theorem transfer_map (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (ψ : B →* C) :
    ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer (ψ.comp φ) := by
  classical
  ext g
  let T : H.LeftTransversal := default
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def φ T g,
    MonoidHom.transfer_def (ψ.comp φ) T g]
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

/-- Transfer evaluated using any chosen representative of each left coset. -/
theorem transfer_eq_prod_representatives (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H,
        φ ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
          have hq : QuotientGroup.mk (f q) = q := hf q
          have hq' : QuotientGroup.mk (f (g⁻¹ • q)) = g⁻¹ • q := hf _
          have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
              QuotientGroup.mk (g * f (g⁻¹ • q)) := by
            calc
              QuotientGroup.mk (f q) = q := hq
              _ = g • (g⁻¹ • q) := by simp
              _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hq']
              _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
                rw [MulAction.Quotient.smul_mk, smul_eq_mul]
          simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩ := by
  classical
  let T : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [MonoidHom.transfer_def φ T g]
  unfold Subgroup.leftTransversals.diff
  apply Finset.prod_congr rfl
  intro q _
  have hrep (r : K ⧸ H) : (T.2.leftQuotientEquiv r : K) = f r :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf r
  have hvalue :
      ((T.2.leftQuotientEquiv q : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv q : K)) =
        (f q)⁻¹ * g * f (g⁻¹ • q) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [hrep, smul_eq_mul]
    group
  congr 1
  apply Subtype.ext
  exact hvalue

/-- Transfer from a subgroup containing every group element is evaluation. -/
theorem transfer_of_forall_mem (H : Subgroup K) [H.FiniteIndex]
    (h : ∀ x : K, x ∈ H) (φ : H →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, h g⟩ := by
  classical
  have htop : H = ⊤ := top_unique (fun x _ => h x)
  letI : Subsingleton (K ⧸ H) := by
    rw [htop]
    exact QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ H) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  have hval : ((g • T).2.leftQuotientEquiv default : K) =
      g * (T.2.leftQuotientEquiv default : K) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  have hterm :
      (⟨(T.2.leftQuotientEquiv default : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv default : K),
        Subgroup.leftTransversals.diff._proof_2 T (g • T) default⟩ : H) =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    exact congrArg (fun z : K => a⁻¹ * z) hval
  rw [hterm]
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, h a⟩ : H)⁻¹ * ⟨g, h g⟩ * ⟨a, h a⟩ =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restricting a transfer to the same open subgroup is the canonical map to
its topological abelianization. -/
theorem orbitTransferRaw_self (U : Subgroup G)
    (hFI : (U.subgroupOf U).FiniteIndex) (x : U) :
    orbitTransferRaw G U U le_rfl hFI x = QuotientGroup.mk x := by
  unfold orbitTransferRaw
  letI : (U.subgroupOf U).FiniteIndex := hFI
  rw [transfer_of_forall_mem]
  · rfl
  · intro y
    exact y.2

/-- A representative of a left coset in a tower is the product of outer
and inner representatives. This fixes the indexing of the tower transfer. -/
theorem quotientEquivProdOfLE_rep {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r) =
      QuotientGroup.mk (f q * (r.out : K)) := by
  rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
  refine Quotient.ind' ?_ r
  intro b
  change QuotientGroup.mk (f q * (b : K)) =
    QuotientGroup.mk (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K))
  have hb : (QuotientGroup.mk b : H ⧸ J.subgroupOf H) =
      QuotientGroup.mk ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out) := by
    exact (Quotient.out_eq' _).symm
  have hJ : b⁻¹ * (Quotient.mk'' b : H ⧸ J.subgroupOf H).out ∈ J.subgroupOf H :=
    QuotientGroup.eq.mp hb
  apply QuotientGroup.eq.mpr
  change (f q * (b : K))⁻¹ * (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K)) ∈ J
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hJ

/-- The outer coset coordinate of `g⁻¹` acting on a tower coset. -/
theorem quotientEquivProdOfLE_action_fst {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).1 =
        g⁻¹ • q := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  change QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) = g⁻¹ • q
  calc
    QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) =
        g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
          exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
    _ = g⁻¹ • QuotientGroup.mk (f q) := by
      rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
    _ = g⁻¹ • q := by rw [hf q]

/-- The element of the middle subgroup which controls the inner coordinate
of the action on a tower of cosets. -/
noncomputable def towerActionElement (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) : H :=
  ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
    have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
        QuotientGroup.mk (g * f (g⁻¹ • q)) := by
      calc
        QuotientGroup.mk (f q) = q := hf q
        _ = g • (g⁻¹ • q) := by simp
        _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hf _]
        _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩

@[simp] theorem towerActionElement_coe (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) :
    (towerActionElement H f hf g q : K) =
      (f q)⁻¹ * g * f (g⁻¹ • q) := rfl

/-- The representative product formula in terms of the subgroup element
determined by the action on a coset. -/
theorem transfer_eq_prod_towerActionElement (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (towerActionElement H f hf g q) :=
  transfer_eq_prod_representatives H φ f hf g

/-- The second coordinate of the action in a tower of left cosets. -/
theorem quotientEquivProdOfLE_action_snd {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).2 =
        (towerActionElement H f hf g q)⁻¹ • r := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  simp only [Quotient.map'_mk'']
  let z : K := g⁻¹ * (f q * (r.out : K))
  have houter : (QuotientGroup.mk z : K ⧸ H) = g⁻¹ • q := by
    calc
      QuotientGroup.mk z = g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
        exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
      _ = g⁻¹ • QuotientGroup.mk (f q) := by
        rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
      _ = g⁻¹ • q := by rw [hf q]
  have hz : (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z ∈ H := by
    apply QuotientGroup.eq.mp
    exact hf _
  let zH : H := ⟨(f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z, hz⟩
  have hzval : zH = (towerActionElement H f hf g q)⁻¹ *
      ⟨r.out, r.out.2⟩ := by
    apply Subtype.ext
    change (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    rw [houter]
    change (f (g⁻¹ • q))⁻¹ * (g⁻¹ * (f q * (r.out : K))) =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    simp only [Subgroup.coe_inv, towerActionElement_coe]
    group
  change QuotientGroup.mk zH = _
  rw [hzval]
  change (towerActionElement H f hf g q)⁻¹ •
      (QuotientGroup.mk r.out : H ⧸ J.subgroupOf H) = _
  simp only [Quotient.out_eq' r]

/-- Chosen outer and inner representatives combine into a representative
for every coset of the smallest subgroup. -/
noncomputable def towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (p : K ⧸ J) : K :=
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  f qr.1 * (s qr.2 : K)

theorem towerRepresentative_rightInverse {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (hs : Function.RightInverse s QuotientGroup.mk) :
    Function.RightInverse (towerRepresentative hJH f hf s) QuotientGroup.mk := by
  intro p
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  have hq : QuotientGroup.mk (f qr.1 * (s qr.2 : K)) =
      (Subgroup.quotientEquivProdOfLE' hJH f hf).symm qr := by
    rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
    have hr : (QuotientGroup.mk (s qr.2) : H ⧸ J.subgroupOf H) =
        QuotientGroup.mk qr.2.out := (hs qr.2).trans (Quotient.out_eq' qr.2).symm
    have hj : (s qr.2)⁻¹ * qr.2.out ∈ J.subgroupOf H := QuotientGroup.eq.mp hr
    conv_rhs => rw [← Quotient.out_eq' qr.2]
    simp only [Quotient.map'_mk'']
    apply QuotientGroup.eq.mpr
    change (f qr.1 * (s qr.2 : K))⁻¹ *
      (f qr.1 * (qr.2.out : K)) ∈ J
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hj
  exact hq.trans ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm_apply_apply p)

/-- The transfer factor for the combined representative is the inner
transfer factor for the outer transfer's subgroup element. -/
theorem towerRepresentative_factor {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (g : K)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (towerRepresentative hJH f hf s
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)))⁻¹ * g *
      towerRepresentative hJH f hf s
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (s r)⁻¹ * (towerActionElement H f hf g q : K) *
        (s ((towerActionElement H f hf g q)⁻¹ • r) : K) := by
  have hcoord :
      (Subgroup.quotientEquivProdOfLE' hJH f hf)
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (g⁻¹ • q, (towerActionElement H f hf g q)⁻¹ • r) := by
    apply Prod.ext
    · exact quotientEquivProdOfLE_action_fst hJH f hf g q r
    · exact quotientEquivProdOfLE_action_snd hJH f hf g q r
  unfold towerRepresentative
  rw [(Subgroup.quotientEquivProdOfLE' hJH f hf).apply_symm_apply, hcoord]
  simp only [towerActionElement_coe, Subgroup.coe_inv]
  group

/-- The subgroup elements in the direct and iterated transfer products agree. -/
theorem towerActionElement_towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (hs : Function.RightInverse s QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    towerActionElement J (towerRepresentative hJH f hf s)
        (towerRepresentative_rightInverse hJH f hf s hs) g
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (Subgroup.subgroupOfEquivOfLe hJH)
        (towerActionElement (J.subgroupOf H) s hs
          (towerActionElement H f hf g q) r) := by
  apply Subtype.ext
  exact towerRepresentative_factor hJH f hf s g q r

/-- Transfer along a tower of finite-index subgroups is the composite
of the two transfers, with the subgroup-of-subgroup identified with `J`. -/
theorem transfer_tower {J H : Subgroup K} (hJH : J ≤ H)
    [J.FiniteIndex] [H.FiniteIndex] [(J.subgroupOf H).FiniteIndex]
    (φ : J →* B) :
    MonoidHom.transfer φ =
      MonoidHom.transfer
        (MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)) := by
  classical
  ext g
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let s : H ⧸ J.subgroupOf H → H := Quotient.out
  have hs : Function.RightInverse s QuotientGroup.mk := Quotient.out_eq'
  let t := towerRepresentative hJH f hf s
  have ht : Function.RightInverse t QuotientGroup.mk :=
    towerRepresentative_rightInverse hJH f hf s hs
  let E := Subgroup.quotientEquivProdOfLE' hJH f hf
  let φinner : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φmiddle : H →* B := MonoidHom.transfer φinner
  letI : Fintype (K ⧸ J) := J.fintypeQuotientOfFiniteIndex
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (H ⧸ J.subgroupOf H) :=
    (J.subgroupOf H).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ g = MonoidHom.transfer φmiddle g
  rw [transfer_eq_prod_towerActionElement J φ t ht g,
    transfer_eq_prod_towerActionElement H φmiddle f hf g]
  calc
    ∏ p : K ⧸ J, φ (towerActionElement J t ht g p) =
        ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φ (towerActionElement J t ht g (E.symm qr)) := by
            exact (E.symm.prod_comp _).symm
    _ = ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g qr.1) qr.2) := by
            apply Finset.prod_congr rfl
            intro qr _
            rcases qr with ⟨q, r⟩
            exact congrArg φ (towerActionElement_towerRepresentative hJH f hf s hs g q r)
    _ = ∏ q : K ⧸ H, ∏ r : H ⧸ J.subgroupOf H,
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g q) r) := Fintype.prod_prod_type _
    _ = ∏ q : K ⧸ H, φmiddle (towerActionElement H f hf g q) := by
          apply Finset.prod_congr rfl
          intro q _
          exact (transfer_eq_prod_towerActionElement
            (J.subgroupOf H) φinner s hs (towerActionElement H f hf g q)).symm

/-- A group equivalence sends left cosets to left cosets of the mapped subgroup. -/
def quotientEquivMap {L : Type*} [Group L] (e : K ≃* L) (H : Subgroup K) :
    K ⧸ H ≃ L ⧸ H.map e.toMonoidHom :=
  Quotient.congr e.toEquiv (by
    intro a b
    dsimp
    rw [← Quotient.eq'', ← Quotient.eq'', QuotientGroup.eq, QuotientGroup.eq,
      ← map_inv, ← map_mul]
    constructor
    · intro hab
      exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact e.injective heq ▸ hx)

theorem quotientEquivMap_mk {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (a : K) :
    quotientEquivMap e H (QuotientGroup.mk a) = QuotientGroup.mk (e a) := rfl

theorem quotientEquivMap_smul {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (g : K) (p : K ⧸ H) :
    quotientEquivMap e H (g • p) = e g • quotientEquivMap e H p := by
  induction p using Quotient.inductionOn with | h a =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientEquivMap_mk, map_mul,
      quotientEquivMap_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Representatives transported by a group equivalence remain representatives. -/
theorem quotientEquivMap_representatives {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk) :
    Function.RightInverse
      (fun q : L ⧸ H.map e.toMonoidHom =>
        e (f ((quotientEquivMap e H).symm q))) QuotientGroup.mk := by
  intro q
  have h := congrArg (quotientEquivMap e H)
    (hf ((quotientEquivMap e H).symm q))
  rw [quotientEquivMap_mk, Equiv.apply_symm_apply] at h
  exact h

/-- A transfer factor is preserved by transporting the subgroup and its
cosets along a group equivalence. -/
theorem towerActionElement_equiv {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (p : K ⧸ H) :
    (e.subgroupMap H) (towerActionElement H f hf g p) =
      towerActionElement (H.map e.toMonoidHom)
        (fun q : L ⧸ H.map e.toMonoidHom =>
          e (f ((quotientEquivMap e H).symm q)))
        (quotientEquivMap_representatives e H f hf)
        (e g) (quotientEquivMap e H p) := by
  apply Subtype.ext
  have hact : (quotientEquivMap e H).symm ((e g)⁻¹ • quotientEquivMap e H p) =
      g⁻¹ • p := by
    rw [← map_inv, ← quotientEquivMap_smul, Equiv.symm_apply_apply]
  simp only [MulEquiv.coe_subgroupMap_apply, towerActionElement_coe,
    Equiv.symm_apply_apply, hact, map_mul, map_inv]

/-- Transfer is natural under a group equivalence of the ambient groups. -/
theorem transfer_equiv {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) [H.FiniteIndex] [(H.map e.toMonoidHom).FiniteIndex]
    (φ : H.map e.toMonoidHom →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) := by
  classical
  ext g
  let E := quotientEquivMap e H
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let fL : L ⧸ H.map e.toMonoidHom → L :=
    fun q => e (f (E.symm q))
  have hfL : Function.RightInverse fL QuotientGroup.mk :=
    quotientEquivMap_representatives e H f hf
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (L ⧸ H.map e.toMonoidHom) :=
    (H.map e.toMonoidHom).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ (e g) =
    MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) g
  rw [transfer_eq_prod_towerActionElement (H.map e.toMonoidHom) φ fL hfL (e g),
    transfer_eq_prod_towerActionElement H
      (φ.comp (e.subgroupMap H).toMonoidHom) f hf g]
  calc
    ∏ q : L ⧸ H.map e.toMonoidHom,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) q) =
      ∏ p : K ⧸ H,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) (E p)) := by
          exact (E.prod_comp _).symm
    _ = ∏ p : K ⧸ H,
        (φ.comp (e.subgroupMap H).toMonoidHom)
          (towerActionElement H f hf g p) := by
          apply Finset.prod_congr rfl
          intro p _
          exact congrArg φ (towerActionElement_equiv e H f hf g p).symm

/-- Mapping the nested subgroup in a tower through the canonical ambient
equivalence gives the subgroup at the middle level. -/
theorem subgroupOfTower_map {J H U : Subgroup K}
    (hHU : H ≤ U) :
    ((J.subgroupOf U).subgroupOf (H.subgroupOf U)).map
      (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom =
        J.subgroupOf H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨⟨x.1, hHU x.2⟩, x.2⟩, hx, ?_⟩
    rfl

theorem transfer_subgroup_congr {H H' : Subgroup K} (h : H = H')
    [H.FiniteIndex] [H'.FiniteIndex] (φ : H' →* B) :
    MonoidHom.transfer (φ.comp (MulEquiv.subgroupCongr h).toMonoidHom) =
      MonoidHom.transfer φ := by
  cases h
  rfl

/-- Transfer in an ambient subgroup tower, expressed using the original
middle and small subgroups rather than nested subtype groups. -/
theorem transfer_subgroupOf_tower {J H U : Subgroup K}
    (hJU : J ≤ U) (hHU : H ≤ U) (hJH : J ≤ H)
    [(J.subgroupOf U).FiniteIndex] [(H.subgroupOf U).FiniteIndex]
    [(J.subgroupOf H).FiniteIndex] (φ : J →* B) :
    MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom) =
      MonoidHom.transfer
        ((MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)).comp
            (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom) := by
  let J' := J.subgroupOf U
  let H' := H.subgroupOf U
  have hJ'H' : J' ≤ H' := by
    intro x hx
    exact hJH hx
  let N := J'.subgroupOf H'
  let e := Subgroup.subgroupOfEquivOfLe hHU
  have hmap : N.map e.toMonoidHom = J.subgroupOf H := subgroupOfTower_map hHU
  letI : N.FiniteIndex := inferInstance
  letI : (N.map e.toMonoidHom).FiniteIndex := hmap ▸ inferInstance
  let φU : J' →* B := φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom
  let φH : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φN : N →* B := φU.comp (Subgroup.subgroupOfEquivOfLe hJ'H').toMonoidHom
  let φmap : N.map e.toMonoidHom →* B :=
    φH.comp (MulEquiv.subgroupCongr hmap).toMonoidHom
  have hφ : φmap.comp (e.subgroupMap N).toMonoidHom = φN := by
    ext x
    rfl
  have htransferMap : MonoidHom.transfer φmap = MonoidHom.transfer φH := by
    exact transfer_subgroup_congr hmap φH
  have hnat := transfer_equiv e N φmap
  rw [hφ, htransferMap] at hnat
  change MonoidHom.transfer φU =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  rw [transfer_tower hJ'H' φU]
  change MonoidHom.transfer (MonoidHom.transfer φN) =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  simpa only [] using congrArg (fun ψ : H' →* B => MonoidHom.transfer ψ) hnat.symm

/-- Raw orbit transfer composes along a tower of open stabilizers. -/
theorem orbitTransferRaw_tower (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hFIWU : (W.subgroupOf U).FiniteIndex)
    (hFIVU : (V.subgroupOf U).FiniteIndex)
    (hFIWV : (W.subgroupOf V).FiniteIndex) :
    orbitTransferRaw G U W (hWV.trans hVU) hFIWU =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV hFIWV).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (W.subgroupOf U).FiniteIndex := hFIWU
  letI : (V.subgroupOf U).FiniteIndex := hFIVU
  letI : (W.subgroupOf V).FiniteIndex := hFIWV
  let φ : W →* TopologicalAbelianization W :=
    QuotientGroup.mk' ((commutator W).topologicalClosure)
  change MonoidHom.transfer
      (φ.comp (Subgroup.subgroupOfEquivOfLe (hWV.trans hVU)).toMonoidHom) =
    MonoidHom.transfer
      ((MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hWV).toMonoidHom)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom)
  exact transfer_subgroupOf_tower (hWV.trans hVU) hVU hWV φ

theorem orbitTopAbelianizationPull_mk
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (x : U) :
    orbitTopAbelianizationPull G U V h hU hV (QuotientGroup.mk x) =
      orbitTransferRaw G U V h (subgroupOf_finiteIndex G U V hU hV) x := by
  unfold orbitTopAbelianizationPull topAbelianizationLift
  exact QuotientGroup.lift_mk _ _ x

/-- Applying a pull map after raw transfer is transfer with the pulled
coefficient map. -/
theorem orbitTopAbelianizationPull_comp_raw
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {U V W : Subgroup G} [(V.subgroupOf U).FiniteIndex]
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTransferRaw G U V hVU (subgroupOf_finiteIndex G U V hU hV)) =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV
          (subgroupOf_finiteIndex G V W hV hW)).comp
            (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  let φ : V.subgroupOf U →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let ψ := orbitTopAbelianizationPull G V W hWV hV hW
  have hφ : ψ.comp φ =
      (orbitTransferRaw G V W hWV
        (subgroupOf_finiteIndex G V W hV hW)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom := by
    ext x
    exact orbitTopAbelianizationPull_mk G V W hWV hV hW
      ((Subgroup.subgroupOfEquivOfLe hVU) x)
  change ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer _
  rw [transfer_map, hφ]

/-- The contravariant map on topological abelianizations composes along
a tower of open subgroups. -/
theorem orbitTopAbelianizationPull_tower
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V W : Subgroup G) (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    orbitTopAbelianizationPull G U W (hWV.trans hVU) hU hW =
      (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTopAbelianizationPull G U V hVU hU hV) := by
  letI : (W.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U W hU hW
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  letI : (W.subgroupOf V).FiniteIndex := subgroupOf_finiteIndex G V W hV hW
  apply MonoidHom.ext
  intro q
  induction q using QuotientGroup.induction_on with | H x =>
    rw [MonoidHom.comp_apply,
      orbitTopAbelianizationPull_mk G U W (hWV.trans hVU) hU hW x,
      orbitTopAbelianizationPull_mk G U V hVU hU hV x]
    have hraw := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTopAbelianizationPull_comp_raw G hVU hWV hU hV hW)
    have htower := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTransferRaw_tower G U V W hVU hWV
        (subgroupOf_finiteIndex G U W hU hW)
        (subgroupOf_finiteIndex G U V hU hV)
        (subgroupOf_finiteIndex G V W hV hW))
    exact htower.trans hraw.symm


end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline9

/- Inlined with attribution from Common/ClassField/OrbitTransferIdentity.lean. -/
section NT0319ConstructionInline10

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

@[simp] theorem orbitTopAbelianizationPull_self (U : Subgroup G)
    (hU : IsOpen (U : Set G)) :
    orbitTopAbelianizationPull G U U le_rfl hU hU =
      MonoidHom.id (TopologicalAbelianization U) := by
  ext x
  exact orbitTransferRaw_self G U _ x

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline10

/- Inlined with attribution from Common/ClassField/OrbitAbelianizationMapLaws.lean. -/
section NT0319ConstructionInline11

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

@[simp] theorem pointAbelianizationPush_id (X : BSet G) (x : X.carrier) :
    pointAbelianizationPush G (𝟙 X) x = AddMonoidHom.id _ := by
  ext a
  rfl

@[simp] theorem pointAbelianizationPull_id (X : BSet G) (x : X.carrier) :
    pointAbelianizationPull G (𝟙 X) x = AddMonoidHom.id _ := by
  unfold pointAbelianizationPull
  have h := orbitTopAbelianizationPull_self G (MulAction.stabilizer G x) (X.cont x)
  exact congrArg MonoidHom.toAdditive h

theorem pointAbelianizationPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    pointAbelianizationPush G (f ≫ g) x =
      (pointAbelianizationPush G g (f.1 x)).comp (pointAbelianizationPush G f x) := by
  ext a
  rfl

@[simp] theorem orbitAbelianizationPull_id (X : BSet G) :
    orbitAbelianizationPull G (𝟙 X) = AddMonoidHom.id (orbitAbelianization G X) := by
  apply AddMonoidHom.ext
  intro a
  funext o
  induction o using Quotient.inductionOn with | h x =>
    change orbitComponentPull G (𝟙 X) (Quotient.mk _ x) (a _) = a _
    unfold orbitComponentPull
    rw [pointAbelianizationPull_id]
    dsimp only [orbitIndexMap, Quotient.map, Quotient.liftOn, Quotient.lift]
    erw [pointConjEquiv_refl]
    rfl

@[simp] theorem orbitAbelianizationPush_id (X : BSet G) :
    orbitAbelianizationPush G (𝟙 X) = AddMonoidHom.id (orbitAbelianization G X) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext j
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
  rw [Finset.sum_eq_single j]
  · unfold orbitComponentPush
    induction j using Quotient.inductionOn with | h x =>
      dsimp only [orbitIndexMap, Quotient.map, Quotient.liftOn, Quotient.lift]
      erw [dif_pos rfl]
      rw [pointAbelianizationPush_id]
      erw [pointConjEquiv_refl]
      rfl
  · intro o _ h
    simp [orbitIndexMap_id, h]
  · simp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline11

/- Inlined with attribution from Common/ClassField/OrbitPushComposition.lean. -/
section NT0319ConstructionInline12

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000 in
theorem orbitComponentPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (o : orbitIndex G X) :
    HEq ((orbitComponentPush G g (orbitIndexMap G f o)).comp (orbitComponentPush G f o))
      (orbitComponentPush G (f ≫ g) o) := by
  induction o using Quotient.inductionOn with | h x =>
    apply heq_of_eq
    apply AddMonoidHom.ext
    intro a
    let r := orbitRepresentative G X (Quotient.mk _ x)
    let s := orbitRepresentative G Y (orbitIndexMap G f (Quotient.mk _ x))
    let t := orbitRepresentative G Z (orbitIndexMap G g (orbitIndexMap G f (Quotient.mk _ x)))
    have hfs := orbitRepresentative_map_related G f (Quotient.mk _ x)
    have hgs := orbitRepresentative_map_related G g (orbitIndexMap G f (Quotient.mk _ x))
    have hgf : MulAction.orbitRel G Z.carrier (g.1 (f.1 r)) (g.1 s) := by
      obtain ⟨v, hv⟩ := hfs
      exact ⟨v, (g.2 v _).symm.trans (congrArg g.1 hv)⟩
    have hn := DFunLike.congr_fun (pointAbelianizationPush_conj G g (f.1 r) s hfs hgf)
      (pointAbelianizationPush G f r a)
    change pointConjEquiv G (g.1 s) t hgs
      (pointAbelianizationPush G g s
        (pointConjEquiv G (f.1 r) s hfs (pointAbelianizationPush G f r a))) = _
    rw [show pointAbelianizationPush G g s
        (pointConjEquiv G (f.1 r) s hfs (pointAbelianizationPush G f r a)) =
        pointConjEquiv G (g.1 (f.1 r)) (g.1 s) hgf
          (pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a)) from hn]
    have hc := DFunLike.congr_fun (pointConjEquiv_trans G _ _ _ hgf hgs
      (orbitRepresentative_map_related G (f ≫ g) (Quotient.mk _ x)))
      (pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a))
    change _ = _ at hc
    rw [show pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a) =
      pointAbelianizationPush G (f ≫ g) r a from
      (DFunLike.congr_fun (pointAbelianizationPush_comp G f g r) a).symm] at hc
    erw [show pointAbelianizationPush G g (f.1 r) (pointAbelianizationPush G f r a) =
      pointAbelianizationPush G (f ≫ g) r a from
      (DFunLike.congr_fun (pointAbelianizationPush_comp G f g r) a).symm]
    exact hc

set_option maxHeartbeats 2000000 in
theorem orbitAbelianizationPush_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (orbitAbelianizationPush G g).comp (orbitAbelianizationPush G f) =
      orbitAbelianizationPush G (f ≫ g) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  letI : Fintype (orbitIndex G Y) := Fintype.ofFinite _
  unfold orbitAbelianizationPush
  rw [finiteDependentPush_comp]
  have hi := orbitIndexMap_comp G f g
  have hp : HEq (fun o => (orbitComponentPush G g (orbitIndexMap G f o)).comp
      (orbitComponentPush G f o)) (orbitComponentPush G (f ≫ g)) := by
    apply Function.hfunext rfl
    intro o o' hoo
    cases hoo
    exact orbitComponentPush_comp G f g o
  exact finiteDependentPush_congr _ _ _ _ hi.symm hp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline12

/- Inlined with attribution from Common/ClassField/ConnectedEvaluationNaturality.lean. -/
section NT0319ConstructionInline13

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Moving the point of a connected object is the canonical conjugation
map on its stabilizer abelianization. -/
theorem connectedPointEvaluation_conj (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) (σ : G) (a : orbitAbelianization G X) :
    connectedPointEvaluation G X hX (σ • x) a =
      (orbitTopAbelianizationConj G x σ).toAdditive
        (connectedPointEvaluation G X hX x a) := by
  classical
  let y : X.carrier := σ • x
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hxy : MulAction.orbitRel G X.carrier x y :=
    ⟨σ⁻¹, by simp [y]⟩
  have hoy : (Quotient.mk _ y : orbitIndex G X) = o :=
    Quotient.sound ⟨σ, rfl⟩
  have hrx : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hry : MulAction.orbitRel G X.carrier r y := by
    obtain ⟨τ, hτ⟩ := hrx
    exact ⟨τ * σ⁻¹, by simp [mul_smul, y, hτ]⟩
  have hcomp := DFunLike.congr_fun (pointConjEquiv_trans G r x y hrx hxy hry) (a o)
  have hmap (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
      pointConjEquiv G x y hxy b =
        (orbitTopAbelianizationConj G x σ).toAdditive b := by
    induction b using Quotient.inductionOn with | h b =>
      rw [pointConjEquiv_apply_mk]
      let τ := Classical.choose hxy
      have hτ : τ • y = x := Classical.choose_spec hxy
      have hk : σ * τ ∈ MulAction.stabilizer G y := by
        change (σ * τ) • y = y
        rw [mul_smul, hτ]
      let k : ↥(MulAction.stabilizer G y) := ⟨σ * τ, hk⟩
      let c : ↥(MulAction.stabilizer G y) := stabilizerConj G x σ b
      have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
        apply Subtype.ext
        simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
        dsimp [k, c, stabilizerConj, MulAut.conj]
        group
      rw [he]
      change (QuotientGroup.mk (k⁻¹ * c * k) :
        TopologicalAbelianization ↥(MulAction.stabilizer G y)) = QuotientGroup.mk c
      simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c
  let hp (q : orbitIndex G X) :
      MulAction.orbitRel G X.carrier (orbitRepresentative G X q) y := by
    obtain ⟨τ, hτ⟩ := hX.2 y (orbitRepresentative G X q)
    exact ⟨τ, hτ⟩
  let F (q : orbitIndex G X) :
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G y)) :=
    pointConjEquiv G (orbitRepresentative G X q) y (hp q) (a q)
  have hy : connectedPointEvaluation G X hX y a = F (Quotient.mk _ y) := by
    change pointConjEquiv G (orbitRepresentative G X (Quotient.mk _ y)) y _
      (a (Quotient.mk _ y)) = _
    exact congrArg (fun e => e (a (Quotient.mk _ y)))
      (pointConjEquiv_choice G _ y _ (hp (Quotient.mk _ y)))
  have ho : F o = pointConjEquiv G r y hry (a o) := by
    exact congrArg (fun e => e (a o)) (pointConjEquiv_choice G r y (hp o) hry)
  calc
    connectedPointEvaluation G X hX y a = F (Quotient.mk _ y) := hy
    _ = F o := congrArg F hoy
    _ = pointConjEquiv G r y hry (a o) := ho
    _ = (orbitTopAbelianizationConj G x σ).toAdditive
        (connectedPointEvaluation G X hX x a) := by
      change _ = (orbitTopAbelianizationConj G x σ).toAdditive
        (pointConjEquiv G r x hrx (a o))
      rw [← hmap]
      exact hcomp.symm

/-- On connected finite `G`-sets, the orbitwise push agrees with inclusion
of point stabilizers under the canonical evaluation at a point. -/
theorem connectedPointEvaluation_push {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G X) :
    connectedPointEvaluation G Y hY (f.1 x) (orbitAbelianizationPush G f a) =
      pointAbelianizationPush G f x (connectedPointEvaluation G X hX x a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hro : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hsp : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hp : orbitIndexMap G f o = p := rfl
  have hsum : (orbitAbelianizationPush G f a) (orbitIndexMap G f o) =
      orbitComponentPush G f o (a o) := by
    letI := orbitIndex_subsingleton G X hX
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single o]
    · simp
    · intro q _ hq
      have hqo : q = o := Subsingleton.elim q o
      exact (hq hqo).elim
    · simp
  change pointConjEquiv G s (f.1 x) hsp ((orbitAbelianizationPush G f a) p) =
    pointAbelianizationPush G f x (pointConjEquiv G r x hro (a o))
  change pointConjEquiv G s (f.1 x) hsp
    ((orbitAbelianizationPush G f a) (orbitIndexMap G f o)) = _
  rw [hsum]
  change pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) = _
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hro
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have htrans := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsp hfrx)
    (pointAbelianizationPush G f r (a o))
  rw [show pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) =
      pointConjEquiv G (f.1 r) (f.1 x) hfrx
        (pointAbelianizationPush G f r (a o)) from htrans]
  exact (DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hro hfrx) (a o)).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline13

/- Inlined with attribution from Common/ClassField/OrbitConjugationTransfer.lean. -/
section NT0319ConstructionInline14

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The choice-independent orbit map is conjugation by any specified element
which carries the first point to the second. -/
theorem pointConjEquiv_eq_conj {X : BSet G} (x : X.carrier) (σ : G)
    (hxy : MulAction.orbitRel G X.carrier x (σ • x))
    (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointConjEquiv G x (σ • x) hxy b =
      (orbitTopAbelianizationConj G x σ).toAdditive b := by
  induction b using Quotient.inductionOn with | h b =>
    rw [pointConjEquiv_apply_mk]
    let τ := Classical.choose hxy
    have hτ : τ • (σ • x) = x := Classical.choose_spec hxy
    have hk : σ * τ ∈ MulAction.stabilizer G (σ • x) := by
      change (σ * τ) • (σ • x) = σ • x
      rw [mul_smul, hτ]
    let k : ↥(MulAction.stabilizer G (σ • x)) := ⟨σ * τ, hk⟩
    let c : ↥(MulAction.stabilizer G (σ • x)) := stabilizerConj G x σ b
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k, c, stabilizerConj, MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * c * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G (σ • x))) = QuotientGroup.mk c
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem stabilizer_subgroupOf_map_conj {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (σ : G) :
    ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))).map
        (MulAction.stabilizerEquivStabilizer
          (show f.1 (σ • x) = σ • f.1 x from f.2 σ x)).toMonoidHom =
      (MulAction.stabilizer G (σ • x)).subgroupOf
        (MulAction.stabilizer G (f.1 (σ • x))) := by
  let e := MulAction.stabilizerEquivStabilizer
    (show f.1 (σ • x) = σ • f.1 x from f.2 σ x)
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (e a : G) ∈ MulAction.stabilizer G (σ • x)
    have hxa : (a : G) ∈ MulAction.stabilizer G x := ha
    change (e a : G) • (σ • x) = σ • x
    rw [MulAction.stabilizerEquivStabilizer_apply]
    simp only [MulAut.conj_apply]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (σ • ·) hxa
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    change ((e.symm b : G) ∈ MulAction.stabilizer G x)
    have hby : (b : G) ∈ MulAction.stabilizer G (σ • x) := hb
    change (e.symm b : G) • x = x
    rw [MulAction.stabilizerEquivStabilizer_symm_apply]
    simp only [MulAut.conj_apply]
    simp only [mul_smul, inv_inv]
    rw [hby]
    exact inv_smul_smul σ x

theorem pointConjEquiv_eq_stabilizerEquiv {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y) (σ : G) (hσ : y = σ • x)
    (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    pointConjEquiv G x y hxy b =
      (topAbelianizationEquiv (MulAction.stabilizerEquivStabilizer hσ)
        (by
          change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
            (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G y)))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
        (by
          change Continuous (fun a : ↥(MulAction.stabilizer G y) =>
            (⟨σ⁻¹ * a.1 * σ, _⟩ : ↥(MulAction.stabilizer G x)))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)).toAdditive b := by
  induction b using Quotient.inductionOn with | h b =>
    rw [pointConjEquiv_apply_mk]
    let τ := Classical.choose hxy
    have hτ : τ • y = x := Classical.choose_spec hxy
    have hk : σ * τ ∈ MulAction.stabilizer G y := by
      change (σ * τ) • y = y
      rw [mul_smul, hτ]
      exact hσ.symm
    let k : ↥(MulAction.stabilizer G y) := ⟨σ * τ, hk⟩
    let c : ↥(MulAction.stabilizer G y) :=
      MulAction.stabilizerEquivStabilizer hσ b
    have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
      apply Subtype.ext
      simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
      dsimp [k]
      simp only [c, MulAction.stabilizerEquivStabilizer_apply]
      dsimp [MulAut.conj]
      group
    rw [he]
    change (QuotientGroup.mk (k⁻¹ * c * k) :
      TopologicalAbelianization ↥(MulAction.stabilizer G y)) = QuotientGroup.mk c
    simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c

private theorem transfer_equiv_subgroup_eq {K L B : Type*}
    [Group K] [Group L] [CommGroup B]
    (e : K ≃* L) (H : Subgroup K) (J : Subgroup L)
    [H.FiniteIndex] [J.FiniteIndex]
    (he : H.map e.toMonoidHom = J) (φ : J →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer
        (φ.comp ((MulEquiv.subgroupCongr he).toMonoidHom.comp
          (e.subgroupMap H).toMonoidHom)) := by
  subst J
  simpa only [MonoidHom.comp_assoc] using
    (transfer_equiv e H φ)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem orbitTransferRaw_equiv
    (U V U' V' : Subgroup G) (hVU : V ≤ U) (hV'U' : V' ≤ U')
    (hFI : (V.subgroupOf U).FiniteIndex)
    (hFI' : (V'.subgroupOf U').FiniteIndex)
    (eU : U ≃* U') (eV : V ≃* V') (heV : Continuous eV)
    (hmap : (V.subgroupOf U).map eU.toMonoidHom = V'.subgroupOf U')
    (hcompat : ∀ a : V.subgroupOf U,
      (eU a : G) = (eV ((Subgroup.subgroupOfEquivOfLe hVU) a) : G))
    (a : U) :
    orbitTransferRaw G U' V' hV'U' hFI' (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G U V hVU hFI a) := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  letI : (V'.subgroupOf U').FiniteIndex := hFI'
  let H := V.subgroupOf U
  let J := V'.subgroupOf U'
  let φ : J →* TopologicalAbelianization V' :=
    (QuotientGroup.mk' ((commutator V').topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hV'U').toMonoidHom
  let ψ : H →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let t : TopologicalAbelianization V →* TopologicalAbelianization V' :=
    topAbelianizationMap eV.toMonoidHom heV
  have hc : φ.comp ((MulEquiv.subgroupCongr hmap).toMonoidHom.comp
      (eU.subgroupMap H).toMonoidHom) = t.comp ψ := by
    ext b
    change (QuotientGroup.mk
      ((Subgroup.subgroupOfEquivOfLe hV'U')
        ((MulEquiv.subgroupCongr hmap) (eU.subgroupMap H b))) :
          TopologicalAbelianization V') =
      t (QuotientGroup.mk ((Subgroup.subgroupOfEquivOfLe hVU) b))
    rw [topAbelianizationMap_mk]
    congr 1
    apply Subtype.ext
    exact hcompat b
  have ht := transfer_equiv_subgroup_eq eU H J hmap φ
  have hm := transfer_map H ψ t
  change MonoidHom.transfer φ (eU a) = t (MonoidHom.transfer ψ a)
  calc
    MonoidHom.transfer φ (eU a) =
        MonoidHom.transfer (φ.comp
          ((MulEquiv.subgroupCongr hmap).toMonoidHom.comp
            (eU.subgroupMap H).toMonoidHom)) a :=
              DFunLike.congr_fun ht a
    _ = MonoidHom.transfer (t.comp ψ) a := by rw [hc]
    _ = t (MonoidHom.transfer ψ a) := (DFunLike.congr_fun hm a).symm

theorem pointAbelianizationPull_conj_smul {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (σ : G)
    (hxy : MulAction.orbitRel G X.carrier x (σ • x))
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 (σ • x))) :
    (pointAbelianizationPull G f (σ • x)).comp
        (pointConjEquiv G (f.1 x) (f.1 (σ • x)) hfy).toAddMonoidHom =
      (pointConjEquiv G x (σ • x) hxy).toAddMonoidHom.comp
        (pointAbelianizationPull G f x) := by
  let eU := MulAction.stabilizerEquivStabilizer (f.2 σ x)
  let eV := MulAction.stabilizerEquivStabilizer
    (show (σ • x) = σ • x from rfl)
  have heV : Continuous eV := by
    change Continuous (fun a : ↥(MulAction.stabilizer G x) =>
      (⟨σ * a.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G (σ • x))))
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hm := stabilizer_subgroupOf_map_conj G f x σ
  have hc (a : (MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))) :
      (eU a : G) = (eV ((Subgroup.subgroupOfEquivOfLe
        (stabilizer_le_map G f x)) a) : G) := by
    simp only [eU, eV, MulAction.stabilizerEquivStabilizer_apply,
      MulAut.conj_apply]
    rfl
  have hraw (a : ↥(MulAction.stabilizer G (f.1 x))) :
      orbitTransferRaw G (MulAction.stabilizer G (f.1 (σ • x)))
        (MulAction.stabilizer G (σ • x))
        (stabilizer_le_map G f (σ • x))
        (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G (MulAction.stabilizer G (f.1 x))
          (MulAction.stabilizer G x) (stabilizer_le_map G f x)
          (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) a) :=
    orbitTransferRaw_equiv G _ _ _ _ (stabilizer_le_map G f x)
      (stabilizer_le_map G f (σ • x))
      (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _))
      (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _))
      eU eV heV hm hc a
  apply AddMonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    change pointAbelianizationPull G f (σ • x)
      (pointConjEquiv G (f.1 x) (f.1 (σ • x)) hfy (QuotientGroup.mk a)) =
      pointConjEquiv G x (σ • x) hxy
        (pointAbelianizationPull G f x (QuotientGroup.mk a))
    rw [pointConjEquiv_eq_stabilizerEquiv G _ _ hfy σ (f.2 σ x)]
    rw [pointConjEquiv_eq_stabilizerEquiv G _ _ hxy σ rfl]
    change orbitTransferRaw G (MulAction.stabilizer G (f.1 (σ • x)))
        (MulAction.stabilizer G (σ • x))
        (stabilizer_le_map G f (σ • x))
        (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) (eU a) =
      topAbelianizationMap eV.toMonoidHom heV
        (orbitTransferRaw G (MulAction.stabilizer G (f.1 x))
          (MulAction.stabilizer G x) (stabilizer_le_map G f x)
          (subgroupOf_finiteIndex G _ _ (Y.cont _) (X.cont _)) a)
    exact hraw a

theorem pointAbelianizationPull_conj {X Y : BSet G} (f : X ⟶ Y)
    (x y : X.carrier) (hxy : MulAction.orbitRel G X.carrier x y)
    (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)) :
    (pointAbelianizationPull G f y).comp
        (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom =
      (pointConjEquiv G x y hxy).toAddMonoidHom.comp
        (pointAbelianizationPull G f x) := by
  obtain ⟨τ, hτ⟩ := hxy
  let σ := τ⁻¹
  have hy : y = σ • x := by
    calc
      y = τ⁻¹ • (τ • y) := (inv_smul_smul τ y).symm
      _ = τ⁻¹ • x := congrArg (τ⁻¹ • ·) hτ
  subst y
  exact pointAbelianizationPull_conj_smul G f x σ ⟨τ, hτ⟩ hfy

/-- Concrete quotient representative of a specified change of base point. -/
theorem pointConjEquiv_apply_mk_of_smul {X : BSet G}
    (x y : X.carrier) (σ : G) (hσ : σ • y = x)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (a : ↥(MulAction.stabilizer G x)) :
    pointConjEquiv G x y hxy (QuotientGroup.mk a) =
      QuotientGroup.mk
        (⟨σ⁻¹ * a.1 * σ, by
          change (σ⁻¹ * a.1 * σ) • y = y
          simp only [mul_smul]
          rw [hσ, show (a : G) • x = x from a.2]
          simpa only [hσ] using (inv_smul_smul σ y)⟩ : ↥(MulAction.stabilizer G y)) := by
  have hy : y = σ⁻¹ • x := by
    calc
      y = σ⁻¹ • (σ • y) := (inv_smul_smul σ y).symm
      _ = σ⁻¹ • x := congrArg (σ⁻¹ • ·) hσ
  rw [pointConjEquiv_eq_stabilizerEquiv G x y hxy σ⁻¹ hy]
  change (QuotientGroup.mk (MulAction.stabilizerEquivStabilizer hy a) :
    TopologicalAbelianization ↥(MulAction.stabilizer G y)) = _
  congr 1
  apply Subtype.ext
  simp only [MulAction.stabilizerEquivStabilizer_apply, MulAut.conj_apply, inv_inv]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline14

/- Inlined with attribution from Common/ClassField/ConnectedMackeyFibers.lean. -/
section NT0319ConstructionInline15

/-! The coset space in the transfer Mackey formula is the fiber of the
opposite horizontal map in a cartesian square. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Exchange the horizontal maps in a cartesian square. -/
theorem cartesianSq_swap {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    IsCartesianSq G Y' Y X' X f' g' g f := by
  refine ⟨?_, ?_⟩
  · intro w
    exact (h.1 w).symm
  · intro y x hyx
    obtain ⟨w, hw, hu⟩ := h.2 x y hyx.symm
    refine ⟨w, ⟨hw.2, hw.1⟩, ?_⟩
    intro v hv
    exact hu v ⟨hv.2, hv.1⟩

def pointFiberTransport {X Y : BSet G} (f : X ⟶ Y)
    {y z : Y.carrier} (h : y = z) : pointFiber G f y ≃ pointFiber G f z where
  toFun w := ⟨w.1, w.2.trans h⟩
  invFun w := ⟨w.1, w.2.trans h.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- When the upper target is connected, the cosets indexing transfer
identify with the fiber of the other projection in the pullback. -/
noncomputable def connectedMackeyFiberCosetEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')) ≃
        pointFiber G g' x :=
  (connectedFiberCosetEquiv G g hY' y').trans
    ((pointFiberTransport G g hy).trans
      (cartesianPointFiberEquiv G f' g' g f
        (cartesianSq_swap G g' f' f g h) x).symm)

def mackeyFiberInclusion {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.stabilizer G x →* MulAction.stabilizer G (g.1 y') where
  toFun s := ⟨s.1, by
    rw [hy]
    exact (stabilizer_le_map G f x) s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem connectedMackeyFiberCosetEquiv_smul {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) (s : MulAction.stabilizer G x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
        (mackeyFiberInclusion G f g x y' hy s • q) =
      s • connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q := by
  let E := cartesianPointFiberEquiv G f' g' g f
    (cartesianSq_swap G g' f' f g h) x
  apply E.injective
  change E ((connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy)
      (mackeyFiberInclusion G f g x y' hy s • q)) =
    E (s • (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q))
  rw [cartesianPointFiberEquiv_smul]
  dsimp only [E]
  simp only [connectedMackeyFiberCosetEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  apply Subtype.ext
  change ((connectedFiberCosetEquiv G g hY' y')
      (mackeyFiberInclusion G f g x y' hy s • q)).1 =
    s.1 • ((connectedFiberCosetEquiv G g hY' y') q).1
  exact congrArg Subtype.val (connectedFiberCosetEquiv_smul G g hY' y'
    (mackeyFiberInclusion G f g x y' hy s) q)

/-- The Mackey orbit index is the set of source orbits lying over the
chosen point in the cartesian square. -/
noncomputable def connectedMackeyOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
    MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      {o : orbitIndex G X' // orbitIndexMap G g' o = Quotient.mk _ x} := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let E := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
  let Eorbit : MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (pointFiber G g' x) :=
    Quotient.congr E (by
      intro a b
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s, ?_⟩
        have heq := connectedMackeyFiberCosetEquiv_smul
          G g' f' f g h hY' x y' hy s b
        change E (s • b) = s • E b at heq
        exact heq.symm.trans (congrArg E hs)
      · rintro ⟨s, hs⟩
        refine ⟨s, ?_⟩
        apply E.injective
        have heq := connectedMackeyFiberCosetEquiv_smul
          G g' f' f g h hY' x y' hy s b
        change E (s • b) = s • E b at heq
        exact heq.trans hs)
  exact Eorbit.trans (pointFiberOrbitEquivOver G g' x)

theorem connectedMackeyStabilizer {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
    MulAction.stabilizer (MulAction.stabilizer G x) q =
      (MulAction.stabilizer G
        (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1).subgroupOf
          (MulAction.stabilizer G x) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let E := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy
  ext s
  change s • q = q ↔ s.1 • (E q).1 = (E q).1
  constructor
  · intro hs
    have heq := congrArg E hs
    have hsmul := connectedMackeyFiberCosetEquiv_smul
      G g' f' f g h hY' x y' hy s q
    change E (s • q) = s • E q at hsmul
    exact congrArg Subtype.val (hsmul.symm.trans heq)
  · intro hs
    apply E.injective
    have hsmul := connectedMackeyFiberCosetEquiv_smul
      G g' f' f g h hY' x y' hy s q
    change E (s • q) = s • E q at hsmul
    exact hsmul.trans (Subtype.ext hs)

theorem connectedFiberCosetEquiv_apply_out {X Y : BSet G}
    (g : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (q : (MulAction.stabilizer G (g.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 x))) :
    (connectedFiberCosetEquiv G g hX x q).1 = (q.out : G) • x := by
  conv_lhs => rw [← Quotient.out_eq' q]
  rfl

/-- The image of the fiber point under `f'` is the translate of `y'`
specified by its Mackey coset. -/
theorem connectedMackeyFiber_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1 =
      (q.out : G) • y' := by
  let E := cartesianPointFiberEquiv G f' g' g f
    (cartesianSq_swap G g' f' f g h) x
  have hE := E.apply_symm_apply
    ((pointFiberTransport G g hy) (connectedFiberCosetEquiv G g hY' y' q))
  have hv := congrArg Subtype.val hE
  change f'.1 ((connectedMackeyFiberCosetEquiv
    G g' f' f g h hY' x y' hy q).1) = _ at hv
  exact hv.trans
    (connectedFiberCosetEquiv_apply_out G g hY' y' q)

/-- The subgroup-of-the-middle-group action used by the group Mackey
formula has the same orbits as the point stabilizer action. -/
noncomputable def mackeySubgroupOrbitEquiv {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
    (letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
      MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
     MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  apply Quotient.congrRight
  intro a b
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨(Subgroup.subgroupOfEquivOfLe (by
      intro t ht
      rw [hy]
      exact (stabilizer_le_map G f x) ht)) s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨(Subgroup.subgroupOfEquivOfLe (by
      intro t ht
      rw [hy]
      exact (stabilizer_le_map G f x) ht)).symm s, hs⟩

noncomputable def connectedMackeyGroupOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      {o : orbitIndex G X' // orbitIndexMap G g' o = Quotient.mk _ x} :=
  (mackeySubgroupOrbitEquiv G f g x y' hy).trans
    (connectedMackeyOrbitEquiv G g' f' f g h hY' x y' hy)

theorem mackeyPointStabilizerLe {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : X.carrier) (y' : Y'.carrier) (hy : g.1 y' = f.1 x) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (g.1 y') := by
  rw [hy]
  exact stabilizer_le_map G f x

/-- The stabilizer used by the group transfer formula is the geometric
point stabilizer inside `stab(x)`. -/
theorem connectedMackeySubgroupStabilizer_map {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    (MulAction.stabilizer
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y'))) q).map
        (Subgroup.subgroupOfEquivOfLe
          (mackeyPointStabilizerLe G f g x y' hy)).toMonoidHom =
      (MulAction.stabilizer G
        (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1).subgroupOf
          (MulAction.stabilizer G x) := by
  letI : MulAction (MulAction.stabilizer G x)
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :=
    MulAction.compHom _ (mackeyFiberInclusion G f g x y' hy)
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  have hst := connectedMackeyStabilizer G g' f' f g h hY' x y' hy q
  ext s
  rw [Subgroup.mem_map_equiv]
  change e.symm s • q = q ↔ _
  change s • q = q ↔ _
  exact (Subgroup.ext_iff.mp hst) s

/-- Conjugation by the coset representative identifies the image-point
stabilizer with the chosen target-point stabilizer. -/
noncomputable def mackeyGeometricConjugation {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    MulAction.stabilizer G
      (f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1) ≃*
        MulAction.stabilizer G y' :=
  (MulAction.stabilizerEquivStabilizer
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q)).symm

@[simp] theorem mackeyGeometricConjugation_coe {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : MulAction.stabilizer G
      (f'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1)) :
    ((mackeyGeometricConjugation G g' f' f g h hY' x y' hy q a :
        MulAction.stabilizer G y') : G) =
      (q.out : G)⁻¹ * a.1 * (q.out : G) := by
  simp only [mackeyGeometricConjugation,
    MulAction.stabilizerEquivStabilizer_symm_apply, MulAut.conj_apply]
  rw [inv_inv]

theorem mackeyGeometricPush_conj_mk {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : MulAction.stabilizer G
      (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w (QuotientGroup.mk a)) =
      QuotientGroup.mk
        (mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨a.1, (stabilizer_le_map G f' w) a.2⟩) := by
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let hσ : (q.out : G) • y' = f'.1 w :=
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
  let b : MulAction.stabilizer G (f'.1 w) :=
    ⟨a.1, (stabilizer_le_map G f' w) a.2⟩
  change pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩ (QuotientGroup.mk b) = _
  rw [pointConjEquiv_apply_mk_of_smul G (f'.1 w) y' (q.out : G) hσ
    ⟨q.out, hσ⟩ b]
  congr 1

theorem mackeyGeometricPush_conj {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    (pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩).toAddMonoidHom.comp
        (pointAbelianizationPush G f' w) =
      (topAbelianizationMap
        ((mackeyGeometricConjugation G g' f' f g h hY' x y' hy q).toMonoidHom.comp
          { toFun := fun a => ⟨a.1, (stabilizer_le_map G f' w) a.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl })
        (by
          change Continuous (fun a : MulAction.stabilizer G w =>
            (⟨(q.out : G)⁻¹ * a.1 * (q.out : G), _⟩ :
              MulAction.stabilizer G y'))
          exact Continuous.subtype_mk
            ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
      ).toAdditive := by
  dsimp only
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientGroup.induction_on with | H a =>
    exact mackeyGeometricPush_conj_mk G g' f' f g h hY' x y' hy q a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline15

/- Inlined with attribution from Common/ClassField/OrbitCosetDecomposition.lean. -/
section NT0319ConstructionInline16

/-! Explicit orbit-stabilizer coordinates for the coset products entering
the Mackey formula for transfer. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

variable (H A : Type*) [Group H] [MulAction H A]

theorem orbitSigmaEquiv_symm_mk
    (o : MulAction.orbitRel.Quotient H A) (h : H) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm
      ⟨o, QuotientGroup.mk h⟩ = h • o.out := by
  rfl

theorem orbitSigmaEquiv_symm_smul
    (o : MulAction.orbitRel.Quotient H A)
    (q : H ⧸ MulAction.stabilizer H o.out) (h : H) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm
      ⟨o, h • q⟩ = h •
        (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm ⟨o, q⟩ := by
  induction q using Quotient.inductionOn with | h a =>
    change (h * a) • o.out = h • (a • o.out)
    exact mul_smul h a o.out

theorem orbitSigmaEquiv_smul
    (o : MulAction.orbitRel.Quotient H A)
    (q : H ⧸ MulAction.stabilizer H o.out) (h : H) :
    MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A
      (h • (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm ⟨o, q⟩) =
        ⟨o, h • q⟩ := by
  rw [← orbitSigmaEquiv_symm_smul]
  exact Equiv.apply_symm_apply _ _

variable {K : Type*} [Group K]

/-- A stabilizer of a coset acts through its conjugate in the coset subgroup. -/
noncomputable def cosetStabilizerConjugation (J H : Subgroup K) (q : K ⧸ J) :
    MulAction.stabilizer H q →* J where
  toFun h := ⟨q.out⁻¹ * (h.1 : K) * q.out, by
    have he : (QuotientGroup.mk q.out : K ⧸ J) =
        QuotientGroup.mk ((h.1 : K) * q.out) := by
      calc
        QuotientGroup.mk q.out = q := Quotient.out_eq' q
        _ = h.1 • q := h.2.symm
        _ = h.1 • QuotientGroup.mk q.out :=
          congrArg (h.1 • ·) (Quotient.out_eq' q).symm
        _ = QuotientGroup.mk ((h.1 : K) * q.out) := rfl
    simpa only [mul_assoc] using QuotientGroup.eq.mp he⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change q.out⁻¹ * ((a.1 : K) * (b.1 : K)) * q.out =
      (q.out⁻¹ * (a.1 : K) * q.out) * (q.out⁻¹ * (b.1 : K) * q.out)
    group

/-- Representatives adapted to the decomposition into subgroup orbits. -/
noncomputable def orbitCosetRepresentative (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H) (q : K ⧸ J) : K :=
  let a := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J) q
  (s a.1 a.2 : K) * a.1.out.out

theorem orbitCosetRepresentative_rightInverse (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H)
    (hs : ∀ o, Function.RightInverse (s o) QuotientGroup.mk) :
    Function.RightInverse (orbitCosetRepresentative J H s) QuotientGroup.mk := by
  intro q
  let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
  let a := E q
  change QuotientGroup.mk ((s a.1 a.2 : K) * a.1.out.out) = q
  calc
    QuotientGroup.mk ((s a.1 a.2 : K) * a.1.out.out) =
        s a.1 a.2 • (QuotientGroup.mk a.1.out.out : K ⧸ J) := rfl
    _ = s a.1 a.2 • a.1.out :=
      congrArg (s a.1 a.2 • ·) (Quotient.out_eq' a.1.out)
    _ = E.symm ⟨a.1, QuotientGroup.mk (s a.1 a.2)⟩ :=
      (orbitSigmaEquiv_symm_mk H (K ⧸ J) a.1 (s a.1 a.2)).symm
    _ = E.symm a := by rw [hs a.1 a.2]
    _ = q := E.symm_apply_apply q

theorem orbitCosetRepresentative_factor (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H)
    (hs : ∀ o, Function.RightInverse (s o) QuotientGroup.mk)
    (h : H) (o : MulAction.orbitRel.Quotient H (K ⧸ J))
    (q : H ⧸ MulAction.stabilizer H o.out) :
    let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
    (orbitCosetRepresentative J H s (E.symm ⟨o, q⟩))⁻¹ * (h : K) *
      orbitCosetRepresentative J H s ((h⁻¹ : H) • E.symm ⟨o, q⟩) =
        (cosetStabilizerConjugation J H o.out
          (towerActionElement (MulAction.stabilizer H o.out) (s o) (hs o) h q) : K) := by
  dsimp only
  unfold orbitCosetRepresentative
  rw [Equiv.apply_symm_apply, orbitSigmaEquiv_smul]
  change ((s o q : K) * o.out.out)⁻¹ * (h : K) *
      ((s o (h⁻¹ • q) : K) * o.out.out) =
        o.out.out⁻¹ * ((s o q : K)⁻¹ * (h : K) * (s o (h⁻¹ • q) : K)) * o.out.out
  group

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline16

/- Inlined with attribution from Common/ClassField/TransferMackey.lean. -/
section NT0319ConstructionInline17

/-! The orbit form of the Mackey formula for transfer. This supplies the
base-change law required to define the concrete fundamental-group modulation. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open scoped BigOperators
variable {K B : Type*} [Group K] [CommGroup B]

instance cosetStabilizerFiniteIndex (J H : Subgroup K) [J.FiniteIndex]
    (q : K ⧸ J) : (MulAction.stabilizer H q).FiniteIndex := by
  letI : Finite (H ⧸ MulAction.stabilizer H q) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer H q)
      (MulAction.injective_ofQuotientStabilizer H q)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Restricting transfer to a subgroup decomposes as the product of transfers
from the stabilizers of its orbits on the coset space. -/
theorem transfer_mackey_orbits (J H : Subgroup K) [J.FiniteIndex]
    (φ : J →* B) (h : H) :
    letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
    MonoidHom.transfer φ (h : K) =
      ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
        MonoidHom.transfer (φ.comp (cosetStabilizerConjugation J H o.out)) h := by
  classical
  letI : Fintype (K ⧸ J) := J.fintypeQuotientOfFiniteIndex
  letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
  letI (o : MulAction.orbitRel.Quotient H (K ⧸ J)) :
      Fintype (H ⧸ MulAction.stabilizer H o.out) :=
    (MulAction.stabilizer H o.out).fintypeQuotientOfFiniteIndex
  let s (o : MulAction.orbitRel.Quotient H (K ⧸ J)) :
      H ⧸ MulAction.stabilizer H o.out → H := Quotient.out
  have hs (o) : Function.RightInverse (s o) QuotientGroup.mk := Quotient.out_eq'
  let t := orbitCosetRepresentative J H s
  have ht : Function.RightInverse t QuotientGroup.mk :=
    orbitCosetRepresentative_rightInverse J H s hs
  let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
  rw [transfer_eq_prod_towerActionElement J φ t ht (h : K)]
  calc
    ∏ q : K ⧸ J, φ (towerActionElement J t ht (h : K) q) =
        ∏ a : (o : MulAction.orbitRel.Quotient H (K ⧸ J)) ×
            (H ⧸ MulAction.stabilizer H o.out),
          φ (towerActionElement J t ht (h : K) (E.symm a)) :=
      (E.symm.prod_comp _).symm
    _ = ∏ a : (o : MulAction.orbitRel.Quotient H (K ⧸ J)) ×
            (H ⧸ MulAction.stabilizer H o.out),
          (φ.comp (cosetStabilizerConjugation J H a.1.out))
            (towerActionElement (MulAction.stabilizer H a.1.out)
              (s a.1) (hs a.1) h a.2) := by
      apply Finset.prod_congr rfl
      intro a _
      apply congrArg φ
      apply Subtype.ext
      exact orbitCosetRepresentative_factor J H s hs h a.1 a.2
    _ = ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
          ∏ q : H ⧸ MulAction.stabilizer H o.out,
            (φ.comp (cosetStabilizerConjugation J H o.out))
              (towerActionElement (MulAction.stabilizer H o.out) (s o) (hs o) h q) :=
      Fintype.prod_sigma _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro o _
      exact (transfer_eq_prod_towerActionElement (MulAction.stabilizer H o.out)
        (φ.comp (cosetStabilizerConjugation J H o.out)) (s o) (hs o) h).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline17

/- Inlined with attribution from Common/ClassField/TopologicalTransferMackey.lean. -/
section NT0319ConstructionInline18

/-! Descent of the Mackey transfer formula through closed commutator
subgroups, for the actual topological abelianizations. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open LeanNTBench.LocalField
open scoped BigOperators
variable {K B : Type*} [Group K] [CommGroup B]
  [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace B] [IsTopologicalGroup B] [T1Space B]

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem mem_cosetStabilizer_iff (J H : Subgroup K) (q : K ⧸ J) (h : H) :
    h ∈ MulAction.stabilizer H q ↔ q.out⁻¹ * (h : K) * q.out ∈ J := by
  constructor
  · intro hh
    exact (cosetStabilizerConjugation J H q ⟨h, hh⟩).2
  · intro hh
    change h • q = q
    have he : (QuotientGroup.mk q.out : K ⧸ J) =
        QuotientGroup.mk ((h : K) * q.out) :=
      QuotientGroup.eq.mpr (by simpa only [mul_assoc] using hh)
    calc
      h • q = h • (QuotientGroup.mk q.out : K ⧸ J) :=
        congrArg (h • ·) (Quotient.out_eq' q).symm
      _ = QuotientGroup.mk ((h : K) * q.out) := rfl
      _ = QuotientGroup.mk q.out := he.symm
      _ = q := Quotient.out_eq' q

theorem cosetStabilizer_isOpen (J H : Subgroup K) (hJ : IsOpen (J : Set K))
    (q : K ⧸ J) : IsOpen (MulAction.stabilizer H q : Set H) := by
  have he : (MulAction.stabilizer H q : Set H) =
      (fun h : H => q.out⁻¹ * (h : K) * q.out) ⁻¹' (J : Set K) := by
    ext h
    exact mem_cosetStabilizer_iff J H q h
  rw [he]
  exact hJ.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem cosetStabilizerConjugation_continuous (J H : Subgroup K) (q : K ⧸ J) :
    Continuous (cosetStabilizerConjugation J H q) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
    continuous_const

/-- The group-level orbit formula descends to continuous abelianizations.
This is the topological transfer identity underlying Mackey base change. -/
theorem topAbelianization_transfer_mackey (J H : Subgroup K) [J.FiniteIndex]
    (hJ : IsOpen (J : Set K)) (φ : J →* B) (hφ : Continuous φ) :
    letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
    (topAbelianizationLift (MonoidHom.transfer φ) (continuous_transfer J hJ φ hφ)).comp
        (topAbelianizationMap H.subtype continuous_subtype_val) =
      ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
        topAbelianizationLift
          (MonoidHom.transfer (φ.comp (cosetStabilizerConjugation J H o.out)))
          (continuous_transfer _ (cosetStabilizer_isOpen J H hJ o.out) _
            (hφ.comp (cosetStabilizerConjugation_continuous J H o.out))) := by
  classical
  letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
  apply MonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    simp only [MonoidHom.comp_apply, MonoidHom.finset_prod_apply]
    exact transfer_mackey_orbits J H φ a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline18

/- Inlined with attribution from Common/ClassField/OrbitPointProjection.lean. -/
section NT0319ConstructionInline19

/-! Point evaluations of the concrete orbitwise abelianization. These do
not require connectedness and determine every element of the orbit product. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def orbitPointProjection (X : BSet G) (x : X.carrier) :
    orbitAbelianization G X →+
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) :=
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  let hr : MulAction.orbitRel G X.carrier r x := Quotient.exact (Quotient.out_eq o)
  { toFun := fun a => pointConjEquiv G r x hr (a o)
    map_zero' := map_zero _
    map_add' := fun a b => map_add _ (a o) (b o) }

theorem orbitPointProjection_connected (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) :
    orbitPointProjection G X x = (connectedPointEvaluation G X hX x).toAddMonoidHom := rfl

/-- Values at points separate elements of the orbit product, including the
empty G-set. This reduces identities of global maps to pointwise identities. -/
theorem orbitPointProjection_ext (X : BSet G) (a b : orbitAbelianization G X)
    (h : ∀ x : X.carrier, orbitPointProjection G X x a = orbitPointProjection G X x b) :
    a = b := by
  funext o
  induction o using Quotient.inductionOn with | h x =>
    let r := orbitRepresentative G X (Quotient.mk _ x)
    have hr : MulAction.orbitRel G X.carrier r x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk _ x))
    exact (pointConjEquiv G r x hr).injective (h x)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline19

/- Inlined with attribution from Common/ClassField/OrbitPullComposition.lean. -/
section NT0319ConstructionInline20

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Actual transfers between point stabilizers compose along equivariant
maps. No transfer functor or composition axiom is supplied as input. -/
theorem pointAbelianizationPull_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    pointAbelianizationPull G (f ≫ g) x =
      (pointAbelianizationPull G f x).comp (pointAbelianizationPull G g (f.1 x)) := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPull_tower G
      (MulAction.stabilizer G (g.1 (f.1 x)))
      (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
      (stabilizer_le_map G g (f.1 x)) (stabilizer_le_map G f x)
      (Z.cont (g.1 (f.1 x))) (Y.cont (f.1 x)) (X.cont x)) a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline20

/- Inlined with attribution from Common/ClassField/ConnectedPullNaturality.lean. -/
section NT0319ConstructionInline21

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem orbitPointProjection_pull_of_conj {X Y : BSet G}
    (f : X ⟶ Y)
    (hnat : ∀ (x y : X.carrier)
      (hxy : MulAction.orbitRel G X.carrier x y)
      (hfy : MulAction.orbitRel G Y.carrier (f.1 x) (f.1 y)),
      (pointAbelianizationPull G f y).comp
          (pointConjEquiv G (f.1 x) (f.1 y) hfy).toAddMonoidHom =
        (pointConjEquiv G x y hxy).toAddMonoidHom.comp
          (pointAbelianizationPull G f x))
    (x : X.carrier) (a : orbitAbelianization G Y) :
    orbitPointProjection G X x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (orbitPointProjection G Y (f.1 x) a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hrx : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hsfx : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hrx
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have ht := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsfx hfrx)
    ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))
  have hn := DFunLike.congr_fun (hnat r x hrx hfrx)
    ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))
  change pointConjEquiv G r x hrx
      (pointAbelianizationPull G f r
        ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) =
    pointAbelianizationPull G f x (pointConjEquiv G s (f.1 x) hsfx (a p))
  have hn' : pointAbelianizationPull G f x
      (pointConjEquiv G (f.1 r) (f.1 x) hfrx
        ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) =
      pointConjEquiv G r x hrx
        (pointAbelianizationPull G f r
          ((pointConjEquiv G (f.1 r) s hfrs).symm (a p))) := by
    simpa only [AddMonoidHom.comp_apply] using hn
  have ht' : pointConjEquiv G (f.1 r) (f.1 x) hfrx
      ((pointConjEquiv G (f.1 r) s hfrs).symm (a p)) =
      pointConjEquiv G s (f.1 x) hsfx (a p) := by
    simpa only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply] using ht.symm
  exact hn'.symm.trans (congrArg (pointAbelianizationPull G f x) ht')

theorem orbitPointProjection_pull {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G Y) :
    orbitPointProjection G X x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (orbitPointProjection G Y (f.1 x) a) :=
  orbitPointProjection_pull_of_conj G f (pointAbelianizationPull_conj G f) x a

theorem connectedPointEvaluation_pull {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G Y) :
    connectedPointEvaluation G X hX x (orbitAbelianizationPull G f a) =
      pointAbelianizationPull G f x (connectedPointEvaluation G Y hY (f.1 x) a) := by
  simpa only [← orbitPointProjection_connected G X hX x,
    ← orbitPointProjection_connected G Y hY (f.1 x)] using
    orbitPointProjection_pull G f x a

theorem orbitAbelianizationPull_comp {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    orbitAbelianizationPull G (f ≫ g) =
      (orbitAbelianizationPull G f).comp (orbitAbelianizationPull G g) := by
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext G X
  intro x
  calc
    orbitPointProjection G X x (orbitAbelianizationPull G (f ≫ g) a) =
        pointAbelianizationPull G (f ≫ g) x
          (orbitPointProjection G Z (g.1 (f.1 x)) a) :=
            orbitPointProjection_pull G (f ≫ g) x a
    _ = pointAbelianizationPull G f x
          (pointAbelianizationPull G g (f.1 x)
            (orbitPointProjection G Z (g.1 (f.1 x)) a)) := by
              rw [pointAbelianizationPull_comp]
              rfl
    _ = pointAbelianizationPull G f x
          (orbitPointProjection G Y (f.1 x) (orbitAbelianizationPull G g a)) := by
            rw [orbitPointProjection_pull G g (f.1 x) a]
    _ = orbitPointProjection G X x
          ((orbitAbelianizationPull G f).comp (orbitAbelianizationPull G g) a) := by
            simpa only [AddMonoidHom.comp_apply] using
              (orbitPointProjection_pull G f x (orbitAbelianizationPull G g a)).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline21

/- Inlined with attribution from Common/ClassField/OrbitPointPush.lean. -/
section NT0319ConstructionInline22

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- For a connected source, projection of push at the image point agrees with
the inclusion of point stabilizers; the target need not be connected. -/
theorem orbitPointProjection_push_connected {X Y : BSet G}
    (hX : IsConn G X) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G X) :
    orbitPointProjection G Y (f.1 x) (orbitAbelianizationPush G f a) =
      pointAbelianizationPush G f x (orbitPointProjection G X x a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hro : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hsp : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hp : orbitIndexMap G f o = p := rfl
  have hsum : (orbitAbelianizationPush G f a) (orbitIndexMap G f o) =
      orbitComponentPush G f o (a o) := by
    letI := orbitIndex_subsingleton G X hX
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single o]
    · simp
    · intro q _ hq
      have hqo : q = o := Subsingleton.elim q o
      exact (hq hqo).elim
    · simp
  change pointConjEquiv G s (f.1 x) hsp ((orbitAbelianizationPush G f a) p) =
    pointAbelianizationPush G f x (pointConjEquiv G r x hro (a o))
  change pointConjEquiv G s (f.1 x) hsp
    ((orbitAbelianizationPush G f a) (orbitIndexMap G f o)) = _
  rw [hsum]
  change pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) = _
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hro
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have htrans := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsp hfrx)
    (pointAbelianizationPush G f r (a o))
  rw [show pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) =
      pointConjEquiv G (f.1 r) (f.1 x) hfrx
        (pointAbelianizationPush G f r (a o)) from htrans]
  exact (DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hro hfrx) (a o)).symm


theorem orbitPointProjection_push_eq_zero {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (a : orbitAbelianization G X)
    (h : ∀ o : orbitIndex G X, orbitIndexMap G f o ≠ Quotient.mk _ y) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) = 0 := by
  classical
  have hz : orbitAbelianizationPush G f a (Quotient.mk _ y) = 0 := by
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply Finset.sum_eq_zero
    intro o _
    simp only [dif_neg (h o)]
  unfold orbitPointProjection
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hz]
  exact map_zero _

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline22

/- Inlined with attribution from Common/ClassField/OrbitInjectionMaps.lean. -/
section NT0319ConstructionInline23

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitTopAbelianizationPushPull_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (he : U = V) :
    (orbitTopAbelianizationPush G U V h).comp
        (orbitTopAbelianizationPull G U V h hU hV) = MonoidHom.id _ := by
  subst V
  rw [orbitTopAbelianizationPush_self, orbitTopAbelianizationPull_self]
  rfl

theorem orbitTopAbelianizationPullPush_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (he : U = V) :
    (orbitTopAbelianizationPull G U V h hU hV).comp
        (orbitTopAbelianizationPush G U V h) = MonoidHom.id _ := by
  subst V
  rw [orbitTopAbelianizationPush_self, orbitTopAbelianizationPull_self]
  rfl

/-- An equivariant injection does not change point stabilizers, so its
actual inclusion and transfer maps cancel. -/
theorem pointAbelianizationPushPull_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    (pointAbelianizationPush G f x).comp (pointAbelianizationPull G f x) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPushPull_of_eq G _ _ (stabilizer_le_map G f x)
      (Y.cont (f.1 x)) (X.cont x) (stabilizer_eq_of_injective G f hf x)) a

theorem pointAbelianizationPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    (pointAbelianizationPull G f x).comp (pointAbelianizationPush G f x) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  exact DFunLike.congr_fun
    (orbitTopAbelianizationPullPush_of_eq G _ _ (stabilizer_le_map G f x)
      (Y.cont (f.1 x)) (X.cont x) (stabilizer_eq_of_injective G f hf x)) a

theorem orbitComponentPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (o : orbitIndex G X) :
    (orbitComponentPull G f o).comp (orbitComponentPush G f o) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  change pointAbelianizationPull G f _
    ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm
      (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)
        (pointAbelianizationPush G f _ a))) = a
  rw [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (pointAbelianizationPullPush_of_injective G f hf _) a

theorem orbitAbelianizationPush_at_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : orbitAbelianization G X) (o : orbitIndex G X) :
    orbitAbelianizationPush G f a (orbitIndexMap G f o) = orbitComponentPush G f o (a o) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  unfold orbitAbelianizationPush
  exact finiteDependentPush_at_of_injective _ _ _ (orbitIndexMap_injective G f hf) _ a o

theorem orbitAbelianizationPullPush_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) :
    (orbitAbelianizationPull G f).comp (orbitAbelianizationPush G f) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  funext o
  change orbitComponentPull G f o
    (orbitAbelianizationPush G f a (orbitIndexMap G f o)) = a o
  rw [orbitAbelianizationPush_at_of_injective G f hf]
  exact DFunLike.congr_fun (orbitComponentPullPush_of_injective G f hf o) (a o)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline23

/- Inlined with attribution from Common/ClassField/OrbitAbelianizationAdditivity.lean. -/
section NT0319ConstructionInline24

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Transfer is bijective if the two actual stabilizers coincide. -/
theorem orbitPull_bijective_of_eq (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (heq : U = V) :
    Function.Bijective (orbitTopAbelianizationPull G U V h hU hV) := by
  subst V
  have hm := orbitTopAbelianizationPull_self G U hU
  simpa only [hm] using (Function.bijective_id : Function.Bijective (id :
    TopologicalAbelianization U → TopologicalAbelianization U))

/-- Inclusions of invariant subsets restrict by an equivalence on each orbit. -/
theorem pointPull_bijective_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (x : X.carrier) :
    Function.Bijective (pointAbelianizationPull G f x) := by
  exact orbitPull_bijective_of_eq G _ _ _ (Y.cont _) (X.cont _)
    (stabilizer_eq_of_injective G f hf x)

set_option maxHeartbeats 1000000 in
theorem orbitComponentPull_bijective_of_injective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (o : orbitIndex G X) :
    Function.Bijective (orbitComponentPull G f o) := by
  exact (pointPull_bijective_of_injective G f hf _).comp
    (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm.bijective

/-- Splitting a finite G-set into disjoint invariant parts splits its
orbitwise abelianization by the actual restriction maps. -/
noncomputable def orbitAbelianizationDisjointEquiv {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    orbitAbelianization G Z ≃ orbitAbelianization G X × orbitAbelianization G Y := by
  let e := orbitIndexDisjointUnionEquiv G i j h
  let P := fun o : orbitIndex G Z => Additive (TopologicalAbelianization
    ↥(MulAction.stabilizer G (orbitRepresentative G Z o)))
  let ex : (∀ o : orbitIndex G X, P (orbitIndexMap G i o)) ≃ orbitAbelianization G X :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (orbitComponentPull G i o)
      (orbitComponentPull_bijective_of_injective G i h.1 o))
  let ey : (∀ o : orbitIndex G Y, P (orbitIndexMap G j o)) ≃ orbitAbelianization G Y :=
    Equiv.piCongrRight (fun o => Equiv.ofBijective (orbitComponentPull G j o)
      (orbitComponentPull_bijective_of_injective G j h.2.1 o))
  exact ((Equiv.piCongrLeft P e).symm.trans (Equiv.sumPiEquivProdPi (fun o => P (e o)))).trans
    (Equiv.prodCongr ex ey)

theorem orbitAbelianization_additive {X Y Z : BSet G}
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (fun a : orbitAbelianization G Z =>
      (orbitAbelianizationPull G i a, orbitAbelianizationPull G j a)) := by
  exact (orbitAbelianizationDisjointEquiv G i j h).bijective

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline24

/- Inlined with attribution from Common/ClassField/InjectionMackey.lean. -/
section NT0319ConstructionInline25

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitIndexMap_ne_of_not_mem_range {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (h : ¬ ∃ x, f.1 x = y) (o : orbitIndex G X) :
    orbitIndexMap G f o ≠ Quotient.mk _ y := by
  induction o using Quotient.inductionOn with | h x =>
    intro ho
    obtain ⟨s, hs⟩ := Quotient.exact ho
    change s • y = f.1 x at hs
    apply h
    refine ⟨s⁻¹ • x, ?_⟩
    rw [f.2, ← hs, inv_smul_smul]

theorem cartesian_horizontal_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (hf : Function.Injective f.1) :
    Function.Injective f'.1 := by
  intro a b hab
  have hh : g'.1 a = g'.1 b :=
    hf ((h.1 a).trans ((congrArg g.1 hab).trans (h.1 b).symm))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hh.symm, hab.symm⟩).symm

/-- Mackey base change for an inclusion of invariant subobjects. This lets
the full construction reduce arbitrary sources to connected orbit pieces. -/
theorem orbitAbelianization_mackey_of_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (hf : Function.Injective f.1) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  have hf' := cartesian_horizontal_injective G g' f' f g h hf
  have hs : g' ≫ f = f' ≫ g := Subtype.ext (funext h.1)
  have hcomm (b : orbitAbelianization G Y) :
      orbitAbelianizationPull G g' (orbitAbelianizationPull G f b) =
        orbitAbelianizationPull G f' (orbitAbelianizationPull G g b) := by
    calc
      _ = orbitAbelianizationPull G (g' ≫ f) b :=
        (DFunLike.congr_fun (orbitAbelianizationPull_comp G g' f) b).symm
      _ = orbitAbelianizationPull G (f' ≫ g) b := congrArg (fun k => orbitAbelianizationPull G k b) hs
      _ = _ := DFunLike.congr_fun (orbitAbelianizationPull_comp G f' g) b
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext
  intro y
  change orbitPointProjection G Y' y (orbitAbelianizationPush G f'
    (orbitAbelianizationPull G g' a)) = orbitPointProjection G Y' y
      (orbitAbelianizationPull G g (orbitAbelianizationPush G f a))
  by_cases hy : ∃ w, f'.1 w = y
  · obtain ⟨w, rfl⟩ := hy
    have hp : orbitAbelianizationPull G f'
        (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
        orbitAbelianizationPull G f'
          (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) := by
      rw [← hcomm]
      rw [show orbitAbelianizationPull G f' (orbitAbelianizationPush G f'
          (orbitAbelianizationPull G g' a)) = orbitAbelianizationPull G g' a from
        DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G f' hf') _]
      rw [show orbitAbelianizationPull G f (orbitAbelianizationPush G f a) = a from
        DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G f hf) a]
    apply (pointPull_bijective_of_injective G f' hf' w).1
    simpa only [orbitPointProjection_pull] using
      congrArg (orbitPointProjection G X' w) hp
  · have hfy : ¬ ∃ x, f.1 x = g.1 y := by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw, _⟩ := h.2 x y hx
      exact hy ⟨w, hw.2⟩
    rw [orbitPointProjection_push_eq_zero G f' y _
      (orbitIndexMap_ne_of_not_mem_range G f' y hy)]
    rw [orbitPointProjection_pull, orbitPointProjection_push_eq_zero G f (g.1 y) a
      (orbitIndexMap_ne_of_not_mem_range G f (g.1 y) hfy), map_zero]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline25

/- Inlined with attribution from Common/ClassField/MackeyEmptyFiber.lean. -/
section NT0319ConstructionInline26

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- If the chosen target point is not hit by the lower horizontal map,
both sides of the Mackey identity vanish at that point. -/
theorem orbitAbelianization_mackey_empty_fiber {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (y : Y'.carrier) (hy : ¬ ∃ x, f.1 x = g.1 y) (a : orbitAbelianization G X) :
    orbitPointProjection G Y' y
        (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
      orbitPointProjection G Y' y
        (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) := by
  have hy' : ¬ ∃ w, f'.1 w = y := by
    rintro ⟨w, hw⟩
    exact hy ⟨g'.1 w, (h.1 w).trans (congrArg g.1 hw)⟩
  rw [orbitPointProjection_push_eq_zero G f' y _
    (orbitIndexMap_ne_of_not_mem_range G f' y hy')]
  rw [orbitPointProjection_pull, orbitPointProjection_push_eq_zero G f (g.1 y) a
    (orbitIndexMap_ne_of_not_mem_range G f (g.1 y) hy), map_zero]

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline26

/- Inlined with attribution from Common/ClassField/ConnectedMackeyProduct.lean. -/
section NT0319ConstructionInline27

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointMackey_transfer_product {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (x : X.carrier) (y : Y'.carrier)
    (hy : g.1 y = f.1 x) (a : MulAction.stabilizer G x) :
    let K := MulAction.stabilizer G (g.1 y)
    let H := MulAction.stabilizer G y
    let J := (MulAction.stabilizer G x).subgroupOf K
    let φ : H.subgroupOf K →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g y)).toMonoidHom
    letI : (H.subgroupOf K).FiniteIndex :=
      subgroupOf_finiteIndex G K H (Y.cont (g.1 y)) (Y'.cont y)
    letI : Fintype (MulAction.orbitRel.Quotient J (K ⧸ H.subgroupOf K)) := Fintype.ofFinite _
    pointAbelianizationPull G g y (QuotientGroup.mk
      (⟨a.1, mackeyPointStabilizerLe G f g x y hy a.2⟩ : K)) =
      ∏ o : MulAction.orbitRel.Quotient J (K ⧸ H.subgroupOf K),
        MonoidHom.transfer (φ.comp (cosetStabilizerConjugation (H.subgroupOf K) J o.out))
          ((Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y hy)).symm a) := by
  dsimp only
  let K := MulAction.stabilizer G (g.1 y)
  let H := MulAction.stabilizer G y
  let J := (MulAction.stabilizer G x).subgroupOf K
  let φ : H.subgroupOf K →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g y)).toMonoidHom
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (g.1 y)) (Y'.cont y)
  exact transfer_mackey_orbits (H.subgroupOf K) J φ
    ((Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y hy)).symm a)

theorem orbitPointProjection_push_mk_of_eq {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) (y : Y.carrier)
    (hy : y = f.1 x) (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      QuotientGroup.mk (⟨b.1, by rw [hy]; exact (stabilizer_le_map G f x) b.2⟩ :
        MulAction.stabilizer G y) := by
  subst y
  rw [orbitPointProjection_push_connected G hX f x a, hb]
  rfl

theorem orbitPointProjection_pull_push_mk {X Y Y' : BSet G}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (hX : IsConn G X)
    (x : X.carrier) (y : Y'.carrier) (hy : g.1 y = f.1 x)
    (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G Y' y
      (orbitAbelianizationPull G g (orbitAbelianizationPush G f a)) =
    pointAbelianizationPull G g y (QuotientGroup.mk
      (⟨b.1, mackeyPointStabilizerLe G f g x y hy b.2⟩ :
        MulAction.stabilizer G (g.1 y))) := by
  rw [orbitPointProjection_pull,
    orbitPointProjection_push_mk_of_eq G f hX x (g.1 y) hy a b hb]

theorem orbitPointProjection_mk_transport (X : BSet G)
    (x z : X.carrier) (hx : z = x) (a : orbitAbelianization G X)
    (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G X z a = QuotientGroup.mk
      (⟨b.1, by rw [hx]; exact b.2⟩ : MulAction.stabilizer G z) := by
  subst z
  exact hb

/-- It suffices to check the cartesian identity on stabilizer generators
at points in the image; empty fibers contribute zero. -/
theorem orbitAbelianization_mackey_of_point_generators {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hgen : ∀ (x : X.carrier) (y : Y'.carrier), g.1 y = f.1 x →
      ∀ (a : orbitAbelianization G X) (b : MulAction.stabilizer G x),
        orbitPointProjection G X x a = QuotientGroup.mk b →
        orbitPointProjection G Y' y
          (orbitAbelianizationPush G f' (orbitAbelianizationPull G g' a)) =
        orbitPointProjection G Y' y
          (orbitAbelianizationPull G g (orbitAbelianizationPush G f a))) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  apply orbitPointProjection_ext G Y'
  intro y
  by_cases hy : ∃ x, f.1 x = g.1 y
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
      ((orbitPointProjection G X x a).toMul)
    exact hgen x y hx.symm a b hb.symm
  · exact orbitAbelianization_mackey_empty_fiber G g' f' f g h y hy a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline27

/- Inlined with attribution from Common/ClassField/OrbitPushPointFormula.lean. -/
section NT0319ConstructionInline28

/-! Pointwise fiber-sum formula for push, needed to compare the constructed
global maps with the orbit-indexed Mackey transfer formula. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem pointConjEquiv_cast {X : BSet G} {I : Type*} (r : I → X.carrier)
    (i j : I) (z : X.carrier) (h : i = j)
    (hj : MulAction.orbitRel G X.carrier (r j) z)
    (hi : MulAction.orbitRel G X.carrier (r i) z)
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (r i)))) :
    pointConjEquiv G (r j) z hj
        (cast (congrArg (fun k => Additive (TopologicalAbelianization
          ↥(MulAction.stabilizer G (r k)))) h) a) =
      pointConjEquiv G (r i) z hi a := by
  subst j
  rfl

theorem orbitPointProjection_push_sum {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    (hfy : ∀ o : orbitIndex G X,
      MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ o : orbitIndex G X,
        pointConjEquiv G (f.1 (orbitRepresentative G X o)) y (hfy o)
          (pointAbelianizationPush G f (orbitRepresentative G X o) (a o)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  letI := orbitIndex_subsingleton G Y hY
  let p : orbitIndex G Y := Quotient.mk _ y
  let r := orbitRepresentative G Y p
  have hry : MulAction.orbitRel G Y.carrier r y := Quotient.exact (Quotient.out_eq p)
  change pointConjEquiv G r y hry (orbitAbelianizationPush G f a p) = _
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  have hop : orbitIndexMap G f o = p := Subsingleton.elim _ _
  simp only [dif_pos hop]
  have ht := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 (orbitRepresentative G X o))
      (orbitRepresentative G Y (orbitIndexMap G f o)) y
      (orbitRepresentative_map_related G f o)
      (hop.symm ▸ hry) (hfy o))
    (pointAbelianizationPush G f (orbitRepresentative G X o) (a o))
  have hc := pointConjEquiv_cast G (orbitRepresentative G Y)
    (orbitIndexMap G f o) p y hop hry (hop.symm ▸ hry) (orbitComponentPush G f o (a o))
  convert hc.trans ht using 1
  congr 1
  apply eq_of_heq
  simp only [eqRec_heq_iff_heq, heq_cast_iff_heq]
  rfl

theorem orbitPushTerm_at_point {X Y : BSet G} (f : X ⟶ Y)
    (o : orbitIndex G X) (x : X.carrier)
    (hx : (Quotient.mk _ x : orbitIndex G X) = o)
    (y : Y.carrier)
    (hr : MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y)
    (hy : MulAction.orbitRel G Y.carrier (f.1 x) y) (a : orbitAbelianization G X) :
    pointConjEquiv G (f.1 (orbitRepresentative G X o)) y hr
        (pointAbelianizationPush G f (orbitRepresentative G X o) (a o)) =
      pointConjEquiv G (f.1 x) y hy
        (pointAbelianizationPush G f x (orbitPointProjection G X x a)) := by
  subst o
  let r := orbitRepresentative G X (Quotient.mk _ x)
  have hrx : MulAction.orbitRel G X.carrier r x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk _ x))
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨s, hs⟩ := hrx
    exact ⟨s, (f.2 s x).symm.trans (congrArg f.1 hs)⟩
  have hn := DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hrx hfrx)
    (a (Quotient.mk _ x))
  have ht := DFunLike.congr_fun (pointConjEquiv_trans G (f.1 r) (f.1 x) y hfrx hy hr)
    (pointAbelianizationPush G f r (a (Quotient.mk _ x)))
  change _ = pointConjEquiv G (f.1 x) y hy
    (pointAbelianizationPush G f x (pointConjEquiv G r x hrx (a (Quotient.mk _ x))))
  rw [show pointAbelianizationPush G f x (pointConjEquiv G r x hrx (a (Quotient.mk _ x))) =
    pointConjEquiv G (f.1 r) (f.1 x) hfrx
      (pointAbelianizationPush G f r (a (Quotient.mk _ x))) from hn]
  exact ht.symm

theorem orbitPointProjection_push_sum_representatives {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    (xs : orbitIndex G X → X.carrier)
    (hxs : ∀ o, (Quotient.mk _ (xs o) : orbitIndex G X) = o)
    (hfy : ∀ o, MulAction.orbitRel G Y.carrier (f.1 (xs o)) y) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ o : orbitIndex G X, pointConjEquiv G (f.1 (xs o)) y (hfy o)
        (pointAbelianizationPush G f (xs o) (orbitPointProjection G X (xs o) a)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  have hr (o) : MulAction.orbitRel G Y.carrier (f.1 (orbitRepresentative G X o)) y :=
    hY.2 y (f.1 (orbitRepresentative G X o))
  rw [orbitPointProjection_push_sum G f hY y a hr]
  apply Finset.sum_congr rfl
  intro o _
  exact orbitPushTerm_at_point G f o (xs o) (hxs o) y (hr o) (hfy o) a

/-- Reindex the pointwise push formula by any finite set enumerating the
source orbits, for example the subgroup orbits in the Mackey formula. -/
theorem orbitPointProjection_push_sum_equiv {X Y : BSet G}
    (f : X ⟶ Y) (hY : IsConn G Y) (y : Y.carrier) (a : orbitAbelianization G X)
    {I : Type*} [Fintype I] (e : I ≃ orbitIndex G X)
    (xs : I → X.carrier)
    (hxs : ∀ i, (Quotient.mk _ (xs i) : orbitIndex G X) = e i)
    (hfy : ∀ i, MulAction.orbitRel G Y.carrier (f.1 (xs i)) y) :
    orbitPointProjection G Y y (orbitAbelianizationPush G f a) =
      ∑ i : I, pointConjEquiv G (f.1 (xs i)) y (hfy i)
        (pointAbelianizationPush G f (xs i) (orbitPointProjection G X (xs i) a)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  rw [orbitPointProjection_push_sum_representatives G f hY y a
    (fun o => xs (e.symm o))
    (fun o => (hxs (e.symm o)).trans (e.apply_symm_apply o)) (fun o => hfy (e.symm o))]
  exact e.symm.sum_comp (fun i => pointConjEquiv G (f.1 (xs i)) y (hfy i)
    (pointAbelianizationPush G f (xs i) (orbitPointProjection G X (xs i) a)))

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline28

/- Inlined with attribution from Common/ClassField/ConnectedMackeyPushSum.lean. -/
section NT0319ConstructionInline29

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def connectedMackeyAllOrbitEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) :
    MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) ≃
      orbitIndex G X' :=
  (connectedMackeyGroupOrbitEquiv G g' f' f g h hY' x y' hy).trans
    (Equiv.subtypeUnivEquiv (by
      intro o
      letI := orbitIndex_subsingleton G X hX
      exact Subsingleton.elim _ _))

theorem connectedMackeyAllOrbitEquiv_rep {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (o : MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))) :
    (Quotient.mk _
      (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1 :
        orbitIndex G X') = connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy o := by
  have he : connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy
      (Quotient.mk _ o.out) = connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy o :=
    congrArg _ (Quotient.out_eq o)
  exact he

theorem connectedMackey_push_sum {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x) (a : orbitAbelianization G X') :
    let I := MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    letI : Finite I := Finite.of_equiv (orbitIndex G X')
      (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy).symm
    letI : Fintype I := Fintype.ofFinite _
    orbitPointProjection G Y' y' (orbitAbelianizationPush G f' a) =
      ∑ o : I,
        let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1
        pointConjEquiv G (f'.1 w) y'
          ⟨(o.out.out : G),
            (connectedMackeyFiber_image G g' f' f g h hY' x y' hy o.out).symm⟩
          (pointAbelianizationPush G f' w (orbitPointProjection G X' w a)) := by
  classical
  let I := MulAction.orbitRel.Quotient
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (g.1 y')))
      ((MulAction.stabilizer G (g.1 y')) ⧸
        (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
  letI : Finite I := Finite.of_equiv (orbitIndex G X')
    (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy).symm
  letI : Fintype I := Fintype.ofFinite _
  exact orbitPointProjection_push_sum_equiv G f' hY' y' a
    (connectedMackeyAllOrbitEquiv G g' f' f g h hX hY' x y' hy)
    (fun o => (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy o.out).1)
    (connectedMackeyAllOrbitEquiv_rep G g' f' f g h hX hY' x y' hy)
    (fun o => ⟨(o.out.out : G),
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy o.out).symm⟩)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline29

/- Inlined with attribution from Common/ClassField/ConnectedMackeyTerm.lean. -/
section NT0319ConstructionInline30

/-! Identification of an individual group-theoretic Mackey factor with
the pull-push factor attached to the corresponding cartesian fiber orbit. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem connectedMackeyTransferTerm_raw {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y'))) :
    let K := MulAction.stabilizer G (g.1 y')
    let J := MulAction.stabilizer G x
    let H := MulAction.stabilizer G y'
    let J' := J.subgroupOf K
    let S := MulAction.stabilizer J' q
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let T := (MulAction.stabilizer G w).subgroupOf J
    let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
    let φS : S →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        ((Subgroup.subgroupOfEquivOfLe (by
          intro a ha
          exact (stabilizer_le_map G g y') ha)).toMonoidHom.comp
            (cosetStabilizerConjugation (H.subgroupOf K) J' q))
    let φT : T →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a b => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    ∀ (hS : S.FiniteIndex) (hT : T.FiniteIndex),
      (letI : S.FiniteIndex := hS
       letI : T.FiniteIndex := hT
       (MonoidHom.transfer φS).comp e.symm.toMonoidHom =
         MonoidHom.transfer φT) := by
  dsimp only
  intro hS hT
  let K := MulAction.stabilizer G (g.1 y')
  let J := MulAction.stabilizer G x
  let H := MulAction.stabilizer G y'
  let J' := J.subgroupOf K
  let S := MulAction.stabilizer J' q
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let T := (MulAction.stabilizer G w).subgroupOf J
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  have hmap : S.map e.toMonoidHom = T :=
    connectedMackeySubgroupStabilizer_map G g' f' f g h hY' x y' hy q
  let φS : S →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      ((Subgroup.subgroupOfEquivOfLe (by
        intro a ha
        exact (stabilizer_le_map G g y') ha)).toMonoidHom.comp
          (cosetStabilizerConjugation (H.subgroupOf K) J' q))
  let φT : T →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
        map_one' := by
          change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
              (1 : MulAction.stabilizer G (f'.1 w)) = 1
          exact map_one _
        map_mul' := fun a b => by
          apply Subtype.ext
          simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
          group }
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (g.1 y')) (Y'.cont y')
  letI : S.FiniteIndex := hS
  letI : T.FiniteIndex := hT
  letI : (S.map e.toMonoidHom).FiniteIndex := hmap ▸ inferInstance
  let φmap : S.map e.toMonoidHom →* TopologicalAbelianization H :=
    φT.comp (MulEquiv.subgroupCongr hmap).toMonoidHom
  have hcoeff : φmap.comp (e.subgroupMap S).toMonoidHom = φS := by
    ext a
    apply congrArg (QuotientGroup.mk : H → TopologicalAbelianization H)
    apply Subtype.ext
    simp only [MonoidHom.comp_apply]
    rfl
  have hnat := transfer_equiv e S φmap
  rw [hcoeff] at hnat
  have hcongr : MonoidHom.transfer φmap = MonoidHom.transfer φT :=
    transfer_subgroup_congr hmap φT
  apply MonoidHom.ext
  intro a
  have ha := DFunLike.congr_fun hnat (e.symm a)
  change φmap.transfer (e (e.symm a)) = φS.transfer (e.symm a) at ha
  rw [e.apply_symm_apply, hcongr] at ha
  exact ha.symm

theorem connectedMackeyGeometricTerm {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (b : MulAction.stabilizer G
      (g'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1)) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G (g'.1 w))
    let φT : T →* TopologicalAbelianization (MulAction.stabilizer G y') :=
      (QuotientGroup.mk' ((commutator (MulAction.stabilizer G y')).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a c => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
      (X.cont (g'.1 w)) (X'.cont w)
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (pointAbelianizationPull G g' w (QuotientGroup.mk b))) =
      MonoidHom.transfer φT b := by
  dsimp only
  let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
  let hσ : (q.out : G) • y' = f'.1 w :=
    (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
  let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G (g'.1 w))
  let φ0 : T →* TopologicalAbelianization (MulAction.stabilizer G w) :=
    (QuotientGroup.mk' ((commutator (MulAction.stabilizer G w)).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe (stabilizer_le_map G g' w)).toMonoidHom
  let ψ : TopologicalAbelianization (MulAction.stabilizer G w) →*
      TopologicalAbelianization (MulAction.stabilizer G y') :=
    topAbelianizationMap
      ((mackeyGeometricConjugation G g' f' f g h hY' x y' hy q).toMonoidHom.comp
        { toFun := fun a => ⟨a.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl })
      (by
        change Continuous (fun a : MulAction.stabilizer G w =>
          (⟨(q.out : G)⁻¹ * a.1 * (q.out : G), _⟩ :
            MulAction.stabilizer G y'))
        exact Continuous.subtype_mk
          ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
  let φT := ψ.comp φ0
  letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
    (X.cont (g'.1 w)) (X'.cont w)
  have hpull : pointAbelianizationPull G g' w (QuotientGroup.mk b) =
      MonoidHom.transfer φ0 b := by
    change orbitTopAbelianizationPull G _ _ (stabilizer_le_map G g' w)
        (X.cont (g'.1 w)) (X'.cont w) (QuotientGroup.mk b) = _
    simpa only [φ0] using orbitTopAbelianizationPull_mk G
      (MulAction.stabilizer G (g'.1 w)) (MulAction.stabilizer G w)
      (stabilizer_le_map G g' w) (X.cont (g'.1 w)) (X'.cont w) b
  have hpush := DFunLike.congr_fun
    (mackeyGeometricPush_conj G g' f' f g h hY' x y' hy q)
    (pointAbelianizationPull G g' w (QuotientGroup.mk b))
  change (((pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩).toAddMonoidHom.comp
      (pointAbelianizationPush G f' w))
        (pointAbelianizationPull G g' w (QuotientGroup.mk b))) =
      MonoidHom.transfer (ψ.comp φ0) b
  rw [hpush, hpull]
  exact DFunLike.congr_fun (transfer_map T φ0 ψ) b

/-- The geometric factor with its transfer ambient written at the chosen
point `x`.  This is the form used by the group-theoretic Mackey product. -/
theorem connectedMackeyGeometricTerm_at_x {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (z : X.carrier)
    (hz : g'.1 (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1 = z)
    (b : MulAction.stabilizer G z) :
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let bw : MulAction.stabilizer G (g'.1 w) :=
      ⟨b.1, by
        rw [hz]
        exact b.2⟩
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    let T := (MulAction.stabilizer G w).subgroupOf (MulAction.stabilizer G z)
    let φT : T →* TopologicalAbelianization (MulAction.stabilizer G y') :=
      (QuotientGroup.mk' ((commutator (MulAction.stabilizer G y')).topologicalClosure)).comp
        { toFun := fun a => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
            ⟨a.1.1, (stabilizer_le_map G f' w) a.2⟩
          map_one' := by
            change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
                (1 : MulAction.stabilizer G (f'.1 w)) = 1
            exact map_one _
          map_mul' := fun a c => by
            apply Subtype.ext
            simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
            group }
    letI : T.FiniteIndex := subgroupOf_finiteIndex G _ _
      (X.cont z) (X'.cont w)
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (pointAbelianizationPull G g' w (QuotientGroup.mk bw))) =
      MonoidHom.transfer φT b := by
  subst z
  exact connectedMackeyGeometricTerm G g' f' f g h hY'
    x y' hy q b

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem NT0319_inline_orbitPointProjection_mk_transport {X : BSet G}
    (x z : X.carrier) (hx : z = x) (a : orbitAbelianization G X)
    (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    orbitPointProjection G X z a = QuotientGroup.mk
      (⟨b.1, by rw [hx]; exact b.2⟩ : MulAction.stabilizer G z) := by
  subst z
  exact hb

theorem connectedMackeyTerm_of_projection {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hY' : IsConn G Y') (x : X.carrier) (y' : Y'.carrier)
    (hy : g.1 y' = f.1 x)
    (q : (MulAction.stabilizer G (g.1 y')) ⧸
      (MulAction.stabilizer G y').subgroupOf (MulAction.stabilizer G (g.1 y')))
    (a : orbitAbelianization G X) (b : MulAction.stabilizer G x)
    (hb : orbitPointProjection G X x a = QuotientGroup.mk b) :
    let K := MulAction.stabilizer G (g.1 y')
    let J := MulAction.stabilizer G x
    let H := MulAction.stabilizer G y'
    let J' := J.subgroupOf K
    let S := MulAction.stabilizer J' q
    let w := (connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q).1
    let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
    let φS : S →* TopologicalAbelianization H :=
      (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
        ((Subgroup.subgroupOfEquivOfLe (by
          intro c hc
          exact (stabilizer_le_map G g y') hc)).toMonoidHom.comp
            (cosetStabilizerConjugation (H.subgroupOf K) J' q))
    letI : (H.subgroupOf K).FiniteIndex := subgroupOf_finiteIndex G K H
      (Y.cont (g.1 y')) (Y'.cont y')
    letI : S.FiniteIndex := cosetStabilizerFiniteIndex (H.subgroupOf K) J' q
    let hσ : (q.out : G) • y' = f'.1 w :=
      (connectedMackeyFiber_image G g' f' f g h hY' x y' hy q).symm
    pointConjEquiv G (f'.1 w) y' ⟨q.out, hσ⟩
        (pointAbelianizationPush G f' w
          (orbitPointProjection G X' w (orbitAbelianizationPull G g' a))) =
      MonoidHom.transfer φS (e.symm b) := by
  dsimp only
  let K := MulAction.stabilizer G (g.1 y')
  let J := MulAction.stabilizer G x
  let H := MulAction.stabilizer G y'
  let J' := J.subgroupOf K
  let S := MulAction.stabilizer J' q
  let wq := connectedMackeyFiberCosetEquiv G g' f' f g h hY' x y' hy q
  let w := wq.1
  let e := Subgroup.subgroupOfEquivOfLe (mackeyPointStabilizerLe G f g x y' hy)
  let T := (MulAction.stabilizer G w).subgroupOf J
  let bw : MulAction.stabilizer G (g'.1 w) :=
    ⟨b.1, by rw [wq.property]; exact b.2⟩
  let φS : S →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      ((Subgroup.subgroupOfEquivOfLe (by
        intro c hc
        exact (stabilizer_le_map G g y') hc)).toMonoidHom.comp
          (cosetStabilizerConjugation (H.subgroupOf K) J' q))
  let φT : T →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      { toFun := fun c => mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
          ⟨c.1.1, (stabilizer_le_map G f' w) c.2⟩
        map_one' := by
          change mackeyGeometricConjugation G g' f' f g h hY' x y' hy q
              (1 : MulAction.stabilizer G (f'.1 w)) = 1
          exact map_one _
        map_mul' := fun c d => by
          apply Subtype.ext
          simp only [mackeyGeometricConjugation_coe, Subgroup.coe_mul]
          group }
  letI : (H.subgroupOf K).FiniteIndex := subgroupOf_finiteIndex G K H
    (Y.cont (g.1 y')) (Y'.cont y')
  letI : S.FiniteIndex := cosetStabilizerFiniteIndex (H.subgroupOf K) J' q
  letI : T.FiniteIndex := subgroupOf_finiteIndex G J (MulAction.stabilizer G w)
    (X.cont x) (X'.cont w)
  have hproj : orbitPointProjection G X' w (orbitAbelianizationPull G g' a) =
      pointAbelianizationPull G g' w (QuotientGroup.mk bw) := by
    rw [orbitPointProjection_pull]
    have htransport : orbitPointProjection G X (g'.1 w) a = QuotientGroup.mk bw := by
      exact NT0319_inline_orbitPointProjection_mk_transport G x (g'.1 w) wq.property a b hb
    rw [htransport]
  have hgeom := connectedMackeyGeometricTerm_at_x G g' f' f g h hY' x y' hy q
    x wq.property b
  have hraw := connectedMackeyTransferTerm_raw G g' f' f g h hY' x y' hy q
    inferInstance inferInstance
  change _ = MonoidHom.transfer φS (e.symm b)
  rw [hproj]
  exact hgeom.trans (DFunLike.congr_fun hraw b).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline30

/- Inlined with attribution from Common/ClassField/ConnectedMackey.lean. -/
section NT0319ConstructionInline31

/-! Cartesian base change for orbitwise abelianization on connected source
and target, obtained from the transfer double-coset formula. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000 in
theorem orbitAbelianization_mackey_connected {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hX : IsConn G X) (hY' : IsConn G Y') :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply orbitAbelianization_mackey_of_point_generators G g' f' f g h
  intro x y hy a b hb
  rw [orbitPointProjection_pull_push_mk G f g hX x y hy a b hb]
  have hsum := connectedMackey_push_sum G g' f' f g h hX hY' x y hy
    (orbitAbelianizationPull G g' a)
  have hprod := pointMackey_transfer_product G f g x y hy b
  rw [hsum, hprod]
  apply Finset.sum_congr rfl
  intro o ho
  exact connectedMackeyTerm_of_projection G g' f' f g h hY' x y hy o.out a b hb

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline31

/- Inlined with attribution from Common/ClassField/VerticalInjectionMackey.lean. -/
section NT0319ConstructionInline32

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 1000000

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem cartesian_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) : Function.Injective g'.1 := by
  intro a b hab
  have hfy : f'.1 a = f'.1 b :=
    hg ((h.1 a).symm.trans ((congrArg f.1 hab).trans (h.1 b)))
  obtain ⟨w, hw, hu⟩ := h.2 (g'.1 a) (f'.1 a) (h.1 a)
  exact (hu a ⟨rfl, rfl⟩).trans (hu b ⟨hab.symm, hfy.symm⟩).symm

theorem orbitComponentPushPull_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1) (o : orbitIndex G X) :
    (orbitComponentPush G f o).comp (orbitComponentPull G f o) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  change pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)
    (pointAbelianizationPush G f _ (pointAbelianizationPull G f _
      ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a))) = a
  rw [show pointAbelianizationPush G f _
      (pointAbelianizationPull G f _
        ((pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a)) =
      (pointConjEquiv G _ _ (orbitRepresentative_map_related G f o)).symm a from
    DFunLike.congr_fun (pointAbelianizationPushPull_of_injective G f hf _) _]
  exact AddEquiv.apply_symm_apply _ a

theorem orbitAbelianizationPushPull_at_of_injective {X Y : BSet G}
    (f : X ⟶ Y) (hf : Function.Injective f.1)
    (a : orbitAbelianization G Y) (o : orbitIndex G X) :
    orbitAbelianizationPush G f (orbitAbelianizationPull G f a)
        (orbitIndexMap G f o) = a (orbitIndexMap G f o) := by
  rw [orbitAbelianizationPush_at_of_injective G f hf]
  exact DFunLike.congr_fun (orbitComponentPushPull_of_injective G f hf o) _

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem cartesian_orbit_preimage_of_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (y : Y'.carrier) (o : orbitIndex G X)
    (ho : orbitIndexMap G f o = Quotient.mk _ (g.1 y)) :
    ∃ w : orbitIndex G X', orbitIndexMap G g' w = o := by
  induction o using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := Quotient.exact ho
    change s • g.1 y = f.1 x at hs
    have hxy : f.1 (s⁻¹ • x) = g.1 y := by
      rw [f.2, ← hs, inv_smul_smul]
    obtain ⟨w, hw, _⟩ := h.2 (s⁻¹ • x) y hxy
    refine ⟨Quotient.mk _ w, ?_⟩
    apply Quotient.sound
    exact ⟨s⁻¹, hw.1.symm⟩

theorem finiteDependentPush_at_congr {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J)
    (p : ∀ i, A i →+ B (f i)) (a b : ∀ i, A i) (j : J)
    (h : ∀ i, f i = j → a i = b i) :
    finiteDependentPush A B f p a j = finiteDependentPush A B f p b j := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem orbitAbelianizationPush_restrict_cartesian_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : orbitAbelianization G X)
    (y : Y'.carrier) :
    orbitAbelianizationPush G f
        (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
        (Quotient.mk _ (g.1 y)) =
      orbitAbelianizationPush G f a (Quotient.mk _ (g.1 y)) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  apply finiteDependentPush_at_congr
  intro o ho
  obtain ⟨w, hw⟩ :=
    cartesian_orbit_preimage_of_vertical_injective G g' f' f g h y o ho
  rw [← hw]
  exact orbitAbelianizationPushPull_at_of_injective G g' hg' a w

theorem orbitAbelianizationPull_push_restrict_cartesian_image {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg' : Function.Injective g'.1) (a : orbitAbelianization G X) :
    orbitAbelianizationPull G g
        (orbitAbelianizationPush G f
          (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))) =
      orbitAbelianizationPull G g (orbitAbelianizationPush G f a) := by
  funext o
  change orbitComponentPull G g o
      (orbitAbelianizationPush G f
        (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
        (orbitIndexMap G g o)) =
    orbitComponentPull G g o
      (orbitAbelianizationPush G f a (orbitIndexMap G g o))
  induction o using Quotient.inductionOn with | h y =>
    change orbitComponentPull G g (Quotient.mk _ y)
        (orbitAbelianizationPush G f
          (orbitAbelianizationPush G g' (orbitAbelianizationPull G g' a))
          (Quotient.mk _ (g.1 y))) =
      orbitComponentPull G g (Quotient.mk _ y)
        (orbitAbelianizationPush G f a (Quotient.mk _ (g.1 y)))
    rw [orbitAbelianizationPush_restrict_cartesian_image G g' f' f g h hg' a y]

/-- Mackey base change when the vertical map on targets is injective. -/
theorem orbitAbelianization_mackey_of_vertical_injective {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (hg : Function.Injective g.1) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  have hg' := cartesian_vertical_injective G g' f' f g h hg
  have hs : g' ≫ f = f' ≫ g := Subtype.ext (funext h.1)
  apply AddMonoidHom.ext
  intro a
  simp only [AddMonoidHom.comp_apply]
  have hr := orbitAbelianizationPull_push_restrict_cartesian_image
    G g' f' f g h hg' a
  let b := orbitAbelianizationPull G g' a
  calc
    orbitAbelianizationPush G f' b =
        orbitAbelianizationPull G g
          (orbitAbelianizationPush G g (orbitAbelianizationPush G f' b)) := by
      symm
      exact DFunLike.congr_fun (orbitAbelianizationPullPush_of_injective G g hg) _
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G (f' ≫ g) b) := by
      congr 1
      exact DFunLike.congr_fun (orbitAbelianizationPush_comp G f' g) b
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G (g' ≫ f) b) := by rw [hs]
    _ = orbitAbelianizationPull G g
          (orbitAbelianizationPush G f (orbitAbelianizationPush G g' b)) := by
      congr 1
      exact (DFunLike.congr_fun (orbitAbelianizationPush_comp G g' f) b).symm
    _ = orbitAbelianizationPull G g (orbitAbelianizationPush G f a) := hr

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline32

/- Inlined with attribution from Common/ClassField/OrbitSubobjects.lean. -/
section NT0319ConstructionInline33

/-! Connected orbit subobjects of finite continuous G-sets, used to reduce
the concrete modulation's structural identities to pointed connected pieces. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

noncomputable def orbitSubobject (X : BSet G) (o : orbitIndex G X) : BSet G where
  carrier := MulAction.orbit G o.out
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

def orbitSubobjectInclusion (X : BSet G) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

theorem orbitSubobject_connected (X : BSet G) (o : orbitIndex G X) :
    IsConn G (orbitSubobject G X o) := by
  constructor
  · exact ⟨⟨o.out, MulAction.mem_orbit_self _⟩⟩
  · intro a b
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    change s • o.out = a.1 at hs
    change t • o.out = b.1 at ht
    refine ⟨t * s⁻¹, Subtype.ext ?_⟩
    change (t * s⁻¹) • a.1 = b.1
    rw [mul_smul, ← hs, inv_smul_smul, ht]

@[simp] theorem orbitSubobjectInclusion_injective (X : BSet G) (o : orbitIndex G X) :
    Function.Injective (orbitSubobjectInclusion G X o).1 := Subtype.val_injective

theorem orbitSubobjectInclusion_orbit (X : BSet G) (o : orbitIndex G X)
    (x : (orbitSubobject G X o).carrier) :
    (Quotient.mk _ ((orbitSubobjectInclusion G X o).1 x) : orbitIndex G X) = o := by
  calc
    Quotient.mk _ x.1 = Quotient.mk _ o.out := Quotient.sound x.2
    _ = o := Quotient.out_eq o

/-- Inclusion of an orbit sends its unique orbit index to the original one. -/
theorem orbitSubobjectInclusion_index (X : BSet G) (o : orbitIndex G X)
    (p : orbitIndex G (orbitSubobject G X o)) :
    orbitIndexMap G (orbitSubobjectInclusion G X o) p = o := by
  induction p using Quotient.inductionOn with | h x =>
    exact orbitSubobjectInclusion_orbit G X o x

/-- Every equivariant map restricts to the corresponding connected orbits. -/
def orbitSubobjectMap {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobject G X o ⟶ orbitSubobject G Y (orbitIndexMap G f o) :=
  ⟨fun x => ⟨f.1 x.1, by
      change MulAction.orbitRel G Y.carrier (f.1 x.1)
        (Quotient.out (orbitIndexMap G f o))
      apply Quotient.exact
      change (Quotient.mk _ (f.1 x.1) : orbitIndex G Y) =
        Quotient.mk _ (Quotient.out (orbitIndexMap G f o))
      rw [Quotient.out_eq]
      change orbitIndexMap G f (Quotient.mk _ x.1) = orbitIndexMap G f o
      exact congrArg (orbitIndexMap G f) (orbitSubobjectInclusion_orbit G X o x)⟩,
    fun s x => Subtype.ext (f.2 s x.1)⟩

theorem orbitSubobjectMap_square {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X) :
    orbitSubobjectMap G f o ≫ orbitSubobjectInclusion G Y (orbitIndexMap G f o) =
      orbitSubobjectInclusion G X o ≫ f := rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline33

/- Inlined with attribution from Common/ClassField/OrbitAbelianizationDecomposition.lean. -/
section NT0319ConstructionInline34

/-! Decomposition into connected orbit contributions, using the actual
push and pull maps. This reduces global structural identities to orbit pieces. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitAbelianization_sum_orbits (X : BSet G) (a : orbitAbelianization G X) :
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    ∑ o : orbitIndex G X,
      orbitAbelianizationPush G (orbitSubobjectInclusion G X o)
        (orbitAbelianizationPull G (orbitSubobjectInclusion G X o) a) = a := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  apply orbitPointProjection_ext
  intro x
  rw [map_sum, Finset.sum_eq_single (Quotient.mk _ x)]
  · let o : orbitIndex G X := Quotient.mk _ x
    let x' : (orbitSubobject G X o).carrier := ⟨x,
      Quotient.exact (Quotient.out_eq o).symm⟩
    let i := orbitSubobjectInclusion G X o
    have hx : i.1 x' = x := rfl
    have hp := orbitPointProjection_push_connected G
      (orbitSubobject_connected G X o) i x' (orbitAbelianizationPull G i a)
    change orbitPointProjection G X x (orbitAbelianizationPush G i
      (orbitAbelianizationPull G i a)) = orbitPointProjection G X x a
    rw [← hx, hp, orbitPointProjection_pull]
    exact DFunLike.congr_fun
      (pointAbelianizationPushPull_of_injective G i
        (orbitSubobjectInclusion_injective G X o) x') _
  · intro o _ ho
    apply orbitPointProjection_push_eq_zero
    intro p
    rw [orbitSubobjectInclusion_index]
    exact ho
  · simp

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline34

/- Inlined with attribution from Common/ClassField/OrbitMackeyRestriction.lean. -/
section NT0319ConstructionInline35

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

noncomputable def orbitSourcePartAction {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : SubMulAction G X'.carrier where
  carrier := {w | g'.1 w ∈ MulAction.orbit G o.out}
  smul_mem' := by
    intro σ w hw
    obtain ⟨τ, hτ⟩ := hw
    refine ⟨σ * τ, ?_⟩
    change τ • o.out = g'.1 w at hτ
    change (σ * τ) • o.out = g'.1 (σ • w)
    rw [mul_smul, hτ, g'.2]

noncomputable def orbitSourcePart {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : BSet G where
  carrier := orbitSourcePartAction G g' o
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

def orbitSourcePartInclusion {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) : orbitSourcePart G g' o ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def orbitSourcePartLeft {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) :
    orbitSourcePart G g' o ⟶ orbitSubobject G X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

theorem orbitSourcePart_cartesian {X X' : BSet G}
    (g' : X' ⟶ X) (o : orbitIndex G X) :
    IsCartesianSq G (orbitSubobject G X o) X (orbitSourcePart G g' o) X'
      (orbitSourcePartLeft G g' o) (orbitSourcePartInclusion G g' o)
      (orbitSubobjectInclusion G X o) g' := by
  constructor
  · intro w
    rfl
  · intro a w hw
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out
      rw [← hw]
      exact a.2
    · exact ⟨Subtype.ext hw.symm, rfl⟩
    · intro z hz
      exact Subtype.ext hz.2

theorem orbitSourcePart_main_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : orbitIndex G X) :
    IsCartesianSq G (orbitSubobject G X o) Y (orbitSourcePart G g' o) Y'
      (orbitSourcePartLeft G g' o)
      (orbitSourcePartInclusion G g' o ≫ f')
      (orbitSubobjectInclusion G X o ≫ f) g := by
  constructor
  · intro w
    exact h.1 w.1
  · intro a b hab
    obtain ⟨w, hw, huniq⟩ := h.2 a.1 b hab
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out
      rw [hw.1]
      exact a.2
    · exact ⟨Subtype.ext hw.1, hw.2⟩
    · intro z hz
      apply Subtype.ext
      exact huniq z.1 ⟨congrArg Subtype.val hz.1, hz.2⟩

/-- The two orbit conditions form an invariant subset of the cartesian source. -/
noncomputable def orbitSquarePartAction {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    SubMulAction G X'.carrier where
  carrier := {w : X'.carrier |
    g'.1 w ∈ MulAction.orbit G o.out ∧ f'.1 w ∈ MulAction.orbit G p.out}
  smul_mem' := by
    intro σ w hw
    constructor
    · obtain ⟨τ, hτ⟩ := hw.1
      refine ⟨σ * τ, ?_⟩
      change τ • o.out = g'.1 w at hτ
      change (σ * τ) • o.out = g'.1 (σ • w)
      rw [mul_smul, hτ, g'.2]
    · obtain ⟨τ, hτ⟩ := hw.2
      refine ⟨σ * τ, ?_⟩
      change τ • p.out = f'.1 w at hτ
      change (σ * τ) • p.out = f'.1 (σ • w)
      rw [mul_smul, hτ, f'.2]

/-- The part of a cartesian source whose two projections lie in specified
orbits of the horizontal source and vertical source. -/
noncomputable def orbitSquarePart {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') : BSet G where
  carrier := orbitSquarePartAction G g' f' o p
  fin := inferInstance
  act := inferInstance
  cont w := by
    have he : {s : G | s • w = w} = {s : G | s • w.1 = w.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X'.cont w.1

def orbitSquarePartInclusion {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ X' :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def orbitSquarePartLeft {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSubobject G X o :=
  ⟨fun w => ⟨g'.1 w.1, w.2.1⟩, fun s w => Subtype.ext (g'.2 s w.1)⟩

def orbitSquarePartRight {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSubobject G Y' p :=
  ⟨fun w => ⟨f'.1 w.1, w.2.2⟩, fun s w => Subtype.ext (f'.2 s w.1)⟩

def orbitSquarePartToSource {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    orbitSquarePart G g' f' o p ⟶ orbitSourcePart G g' o :=
  ⟨fun w => ⟨w.1, w.2.1⟩, fun _ _ => rfl⟩

theorem orbitSquarePart_target_cartesian {X X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    IsCartesianSq G (orbitSourcePart G g' o) Y'
      (orbitSquarePart G g' f' o p) (orbitSubobject G Y' p)
      (orbitSquarePartToSource G g' f' o p)
      (orbitSquarePartRight G g' f' o p)
      (orbitSourcePartInclusion G g' o ≫ f')
      (orbitSubobjectInclusion G Y' p) := by
  constructor
  · intro w
    rfl
  · intro w b hw
    refine ⟨⟨w.1, ⟨w.2, ?_⟩⟩, ?_, ?_⟩
    · change f'.1 w.1 ∈ MulAction.orbit G p.out
      change f'.1 w.1 = b.1 at hw
      rw [hw]
      exact b.2
    · exact ⟨rfl, Subtype.ext hw⟩
    · intro z hz
      apply Subtype.ext
      exact congrArg (fun t : (orbitSourcePart G g' o).carrier => t.1) hz.1

theorem orbitSquarePart_cartesian {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g)
    (o : orbitIndex G X) (p : orbitIndex G Y') :
    IsCartesianSq G (orbitSubobject G X o) Y
      (orbitSquarePart G g' f' o p) (orbitSubobject G Y' p)
      (orbitSquarePartLeft G g' f' o p) (orbitSquarePartRight G g' f' o p)
      (orbitSubobjectInclusion G X o ≫ f)
      (orbitSubobjectInclusion G Y' p ≫ g) := by
  constructor
  · intro w
    exact h.1 w.1
  · intro a b hab
    obtain ⟨w, hw, huniq⟩ := h.2 a.1 b.1 hab
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · change g'.1 w ∈ MulAction.orbit G o.out ∧
        f'.1 w ∈ MulAction.orbit G p.out
      rw [hw.1, hw.2]
      exact ⟨a.2, b.2⟩
    · exact ⟨Subtype.ext hw.1, Subtype.ext hw.2⟩
    · intro z hz
      apply Subtype.ext
      exact huniq z.1 ⟨congrArg Subtype.val hz.1, congrArg Subtype.val hz.2⟩

set_option maxHeartbeats 1000000 in
theorem orbitPullInclusions_ext
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X : BSet G) (a b : orbitAbelianization G X)
    (h : ∀ o : orbitIndex G X,
      orbitAbelianizationPull G (orbitSubobjectInclusion G X o) a =
        orbitAbelianizationPull G (orbitSubobjectInclusion G X o) b) : a = b := by
  apply orbitPointProjection_ext G X
  intro x
  let o : orbitIndex G X := Quotient.mk _ x
  let x' : (orbitSubobject G X o).carrier :=
    ⟨x, Quotient.exact (Quotient.out_eq o).symm⟩
  let i := orbitSubobjectInclusion G X o
  have hi : i.1 x' = x := rfl
  have hx := congrArg (fun z => orbitPointProjection G (orbitSubobject G X o) x' z) (h o)
  change orbitPointProjection G (orbitSubobject G X o) x'
      (orbitAbelianizationPull G i a) =
    orbitPointProjection G (orbitSubobject G X o) x'
      (orbitAbelianizationPull G i b) at hx
  rw [orbitPointProjection_pull G i x' a,
    orbitPointProjection_pull G i x' b] at hx
  have hc := DFunLike.congr_fun (pointAbelianizationPushPull_of_injective G i
    (orbitSubobjectInclusion_injective G X o) x')
  have hx' := congrArg (pointAbelianizationPush G i x') hx
  change (pointAbelianizationPush G i x').comp (pointAbelianizationPull G i x')
      (orbitPointProjection G X (i.1 x') a) =
    (pointAbelianizationPush G i x').comp (pointAbelianizationPull G i x')
      (orbitPointProjection G X (i.1 x') b) at hx'
  rw [pointAbelianizationPushPull_of_injective G i
    (orbitSubobjectInclusion_injective G X o) x'] at hx'
  simpa only [AddMonoidHom.id_apply, hi] using hx'

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline35

/- Inlined with attribution from Common/ClassField/GlobalMackeyReduction.lean. -/
section NT0319ConstructionInline36

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Mackey base change on connected horizontal source and connected vertical
source implies base change on all finite continuous `G`-sets. -/
theorem orbitAbelianization_mackey_of_connected
    (hconn : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsConn G X → IsConn G Y' →
      IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f))
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
      (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f) := by
  classical
  apply AddMonoidHom.ext
  intro a
  apply orbitPullInclusions_ext G Y'
  intro p
  let j := orbitSubobjectInclusion G Y' p
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  have hsum := orbitAbelianization_sum_orbits G X a
  rw [← hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  let i := orbitSubobjectInclusion G X o
  let S := orbitSourcePart G g' o
  let k := orbitSourcePartInclusion G g' o
  let l := orbitSourcePartLeft G g' o
  let T := orbitSquarePart G g' f' o p
  let kt := orbitSquarePartToSource G g' f' o p
  let r := orbitSquarePartRight G g' f' o p
  let lt := orbitSquarePartLeft G g' f' o p
  have hs := orbitSourcePart_cartesian G g' o
  have hm := orbitSourcePart_main_cartesian G g' f' f g h o
  have ht := orbitSquarePart_target_cartesian G g' f' o p
  have hc := orbitSquarePart_cartesian G g' f' f g h o p
  have hinj := DFunLike.congr_fun
    (orbitAbelianization_mackey_of_injective G l k i g' hs
      (orbitSubobjectInclusion_injective G X o))
  have hmain := DFunLike.congr_fun
    (orbitAbelianization_mackey_of_vertical_injective G kt r
      (k ≫ f') j ht (orbitSubobjectInclusion_injective G Y' p))
  have hconnected := DFunLike.congr_fun
    (hconn lt r (i ≫ f) (j ≫ g)
      (orbitSubobject_connected G X o) (orbitSubobject_connected G Y' p) hc)
  let z := orbitAbelianizationPull G i a
  have hkl : kt ≫ l = lt := rfl
  have hkf : k ≫ f' = (k ≫ f') := rfl
  calc
    orbitAbelianizationPull G j
        (((orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g'))
          (orbitAbelianizationPush G i z)) =
      orbitAbelianizationPull G j
          (orbitAbelianizationPush G f'
          (orbitAbelianizationPush G k (orbitAbelianizationPull G l z))) := by
            change orbitAbelianizationPull G j
              (orbitAbelianizationPush G f'
                (orbitAbelianizationPull G g' (orbitAbelianizationPush G i z))) = _
            rw [show orbitAbelianizationPull G g' (orbitAbelianizationPush G i z) =
              orbitAbelianizationPush G k (orbitAbelianizationPull G l z) from
                (hinj z).symm]
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPush G (k ≫ f') (orbitAbelianizationPull G l z)) := by
          congr 1
          exact DFunLike.congr_fun (orbitAbelianizationPush_comp G k f') _
    _ = orbitAbelianizationPush G r
        (orbitAbelianizationPull G kt (orbitAbelianizationPull G l z)) := by
          exact (hmain (orbitAbelianizationPull G l z)).symm
    _ = orbitAbelianizationPush G r (orbitAbelianizationPull G lt z) := by
          congr 1
          rw [← hkl]
          exact (DFunLike.congr_fun (orbitAbelianizationPull_comp G kt l) z).symm
    _ = orbitAbelianizationPull G (j ≫ g)
        (orbitAbelianizationPush G (i ≫ f) z) := hconnected z
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPull G g
          (orbitAbelianizationPush G (i ≫ f) z)) := by
          have hp := DFunLike.congr_fun (orbitAbelianizationPull_comp G j g)
            (orbitAbelianizationPush G (i ≫ f) z)
          exact hp
    _ = orbitAbelianizationPull G j
        (orbitAbelianizationPull G g
          (orbitAbelianizationPush G f (orbitAbelianizationPush G i z))) := by
          congr 2
          exact (DFunLike.congr_fun (orbitAbelianizationPush_comp G i f) z).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline36

/- Inlined with attribution from Common/ClassField/PiAbAssembly.lean. -/
section NT0319ConstructionInline37

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def piAbModulationOfConnectedMackey
    (hm : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f)) :
    GModulation G where
  obj := orbitAbelianizationObj G
  pull := orbitAbelianizationPull G
  push := orbitAbelianizationPush G
  pull_id := orbitAbelianizationPull_id G
  push_id := orbitAbelianizationPush_id G
  pull_comp := orbitAbelianizationPull_comp G
  push_comp := fun f g => (orbitAbelianizationPush_comp G f g).symm
  additive := orbitAbelianization_additive G
  mackey := hm

theorem piAbModulationOfConnectedMackey_isPiAb
    (hm : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
      (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
      (orbitAbelianizationPush G f').comp (orbitAbelianizationPull G g') =
        (orbitAbelianizationPull G g).comp (orbitAbelianizationPush G f)) :
    IsPiAbModulation G (piAbModulationOfConnectedMackey G hm)
      (fun X hX x => connectedPointEvaluation G X hX x) := by
  constructor
  · intro X hX x σ a
    exact connectedPointEvaluation_conj G X hX x σ a
  · intro X Y hX hY f x
    constructor
    · intro a
      exact connectedPointEvaluation_pull G hX hY f x a
    · intro a
      exact connectedPointEvaluation_push G hX hY f x a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline37

/- Inlined with attribution from Common/ClassField/PiAbModulation.lean. -/
section NT0319ConstructionInline38

/-! The canonical `πᵃᵇ`-modulation on finite continuous `G`-sets. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The canonical `πᵃᵇ`-modulation: on a finite continuous `G`-set it is
    the product, over its orbits, of the topological abelianizations of point
    stabilizers. Pull is transfer and push is induced by stabilizer inclusion. -/
noncomputable def piAbModulation : GModulation G :=
  piAbModulationOfConnectedMackey G <|
    orbitAbelianization_mackey_of_connected G <| by
      intro X Y X' Y' g' f' f g hX hY' h
      exact orbitAbelianization_mackey_connected G g' f' f g h hX hY'

/-- The canonical modulation has the required point-stabilizer description on
    every connected finite continuous `G`-set. -/
theorem piAbModulation_isPiAb :
    IsPiAbModulation G (piAbModulation G)
      (fun X hX x => connectedPointEvaluation G X hX x) := by
  unfold piAbModulation
  apply piAbModulationOfConnectedMackey_isPiAb G
  intro X Y X' Y' g' f' f g h
  exact orbitAbelianization_mackey_of_connected G
    (fun g' f' f g hX hY' h =>
      orbitAbelianization_mackey_connected G g' f' f g h hX hY')
    g' f' f g h

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline38

/- Inlined with attribution from Common/ClassField/RegularNormCompletion.lean. -/
section NT0319ConstructionInline39

/-! Regular covers used to complete a modulation on every finite `G`-set,
including disconnected ones. -/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common CategoryTheory LeanNTBench.LocalField

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The regular cover of `X` at the finite quotient `G/N`. -/
noncomputable def regularCover (N : OpenNormalSubgroup G) (X : BSet G) : BSet G where
  carrier := (G ⧸ N.toSubgroup) × X.carrier
  fin := inferInstance
  act := inferInstance
  cont := by
    intro p
    have hset : {σ : G | σ • p = p} =
        {σ : G | σ • p.1 = p.1} ∩ {σ : G | σ • p.2 = p.2} := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.smul_def]
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · intro h
        exact Prod.ext h.1 h.2
    rw [hset]
    exact ((quotObj G N.toSubgroup N.isOpen).cont p.1).inter (X.cont p.2)

/-- Projection from a regular cover to its base. -/
def regularProjection (N : OpenNormalSubgroup G) (X : BSet G) :
    regularCover G N X ⟶ X :=
  ⟨Prod.snd, fun _ _ => rfl⟩

/-- A map of bases induces a map of regular covers at the same level. -/
def regularMap (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    regularCover G N X ⟶ regularCover G N Y :=
  ⟨fun p => (p.1, f.1 p.2), fun σ p => by
    exact Prod.ext rfl (f.2 σ p.2)⟩

theorem regularSquare (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    IsCartesianSq G X Y (regularCover G N X) (regularCover G N Y)
      (regularProjection G N X) (regularMap G N f) f
      (regularProjection G N Y) := by
  constructor
  · intro p
    rfl
  · intro x p hp
    refine ⟨(p.1, x), ?_, ?_⟩
    · exact ⟨rfl, Prod.ext rfl hp⟩
    · intro q hq
      have h2 : (q.1, f.1 q.2) = (p.1, p.2) := hq.2
      exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Y.carrier => z.1) h2) hq.1

/-- The same pullback square with its vertical and horizontal maps exchanged. -/
theorem regularSquareSwap (N : OpenNormalSubgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    IsCartesianSq G (regularCover G N Y) Y (regularCover G N X) X
      (regularMap G N f) (regularProjection G N X)
      (regularProjection G N Y) f := by
  constructor
  · intro p
    rfl
  · intro p x hp
    refine ⟨(p.1, x), ?_, ?_⟩
    · exact ⟨Prod.ext rfl hp.symm, rfl⟩
    · intro q hq
      have h1 : (q.1, f.1 q.2) = (p.1, p.2) := hq.1
      exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Y.carrier => z.1) h1) hq.2

/-- A finer finite quotient maps its regular cover to a coarser one. -/
noncomputable def regularRefine (M N : OpenNormalSubgroup G) (hMN : M ≤ N) (X : BSet G) :
    regularCover G M X ⟶ regularCover G N X :=
  ⟨fun p => (QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id G)
      (by simpa using hMN) p.1, p.2), by
    intro σ p
    apply Prod.ext
    · rcases p with ⟨q, x⟩
      induction q using QuotientGroup.induction_on with
      | _ g =>
        change (QuotientGroup.mk (σ * g) : G ⧸ N.toSubgroup) =
          (QuotientGroup.mk σ : G ⧸ N.toSubgroup) * QuotientGroup.mk g
        rfl
    · rfl⟩

theorem regularRefine_projection (M N : OpenNormalSubgroup G)
    (hMN : M ≤ N) (X : BSet G) :
    regularRefine G M N hMN X ≫ regularProjection G N X =
      regularProjection G M X := by
  apply Subtype.ext
  funext p
  rfl

/-- The genuine norm image of the regular cover at one finite quotient. -/
noncomputable def regularNormSubgroup (A : GModulation G) (N : OpenNormalSubgroup G)
    (X : BSet G) : AddSubgroup (A.obj X) :=
  (A.push (regularProjection G N X)).range

theorem regularNormSubgroup_antitone (A : GModulation G)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N) (X : BSet G) :
    regularNormSubgroup G A M X ≤ regularNormSubgroup G A N X := by
  rw [regularNormSubgroup, regularNormSubgroup]
  rintro _ ⟨a, rfl⟩
  refine ⟨A.push (regularRefine G M N hMN X) a, ?_⟩
  have h := congrArg (fun f => A.push f) (regularRefine_projection G M N hMN X)
  change A.push (regularRefine G M N hMN X ≫ regularProjection G N X) =
    A.push (regularProjection G M X) at h
  rw [A.push_comp] at h
  exact congrArg (fun f => f a) h

/-- Norm quotients indexed by all finite regular covers, on every `B(G)` object. -/
noncomputable def regularNormSystem (A : GModulation G) (X : BSet G) :
    QuotientSystem (A.obj X) (OrderDual (OpenNormalSubgroup G)) where
  subgroup N := regularNormSubgroup G A N.ofDual X
  antitone := by
    intro i j hij
    exact regularNormSubgroup_antitone G A j.ofDual i.ofDual hij X

/-- The regular-cover completion of `A(X)`, including disconnected `X`. -/
noncomputable abbrev regularNormCompletion (A : GModulation G) (X : BSet G) :=
  (regularNormSystem G A X).Completion

/-- The canonical map from `A(X)` to its regular-cover completion. -/
noncomputable def regularNormCompletionMap (A : GModulation G) (X : BSet G) :
    A.obj X →+ regularNormCompletion G A X :=
  (regularNormSystem G A X).toCompletion

/-- Push on regular-cover norm quotients for an arbitrary `B(G)` morphism. -/
noncomputable def regularNormPushSystem (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) :
    QuotientSystem.Hom (regularNormSystem G A X) (regularNormSystem G A Y) where
  index := id
  index_mono := monotone_id
  map := A.push f
  respects := by
    intro N
    change regularNormSubgroup G A N.ofDual X ≤
      (regularNormSubgroup G A N.ofDual Y).comap (A.push f)
    rintro _ ⟨a, rfl⟩
    refine ⟨A.push (regularMap G N.ofDual f) a, ?_⟩
    have h : regularProjection G N.ofDual X ≫ f =
        regularMap G N.ofDual f ≫ regularProjection G N.ofDual Y := by
      apply Subtype.ext
      funext p
      rfl
    have hp := congrArg (fun g => A.push g) h
    change A.push (regularProjection G N.ofDual X ≫ f) =
      A.push (regularMap G N.ofDual f ≫ regularProjection G N.ofDual Y) at hp
    rw [A.push_comp, A.push_comp] at hp
    exact (congrArg (fun g => g a) hp).symm

/-- Pull on regular-cover norm quotients follows from the Mackey square. -/
noncomputable def regularNormPullSystem (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) :
    QuotientSystem.Hom (regularNormSystem G A Y) (regularNormSystem G A X) where
  index := id
  index_mono := monotone_id
  map := A.pull f
  respects := by
    intro N
    change regularNormSubgroup G A N.ofDual Y ≤
      (regularNormSubgroup G A N.ofDual X).comap (A.pull f)
    rintro _ ⟨a, rfl⟩
    refine ⟨A.pull (regularMap G N.ofDual f) a, ?_⟩
    have h := A.mackey (regularMap G N.ofDual f)
      (regularProjection G N.ofDual X)
      (regularProjection G N.ofDual Y) f
      (regularSquareSwap G N.ofDual f)
    exact congrArg (fun g => g a) h

/-- Canonical push on the objectwise regular norm completion. -/
noncomputable def regularNormCompletionPush (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) : regularNormCompletion G A X →+ regularNormCompletion G A Y :=
  (regularNormPushSystem G A f).completion

/-- Canonical pull on the objectwise regular norm completion. -/
noncomputable def regularNormCompletionPull (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) : regularNormCompletion G A Y →+ regularNormCompletion G A X :=
  (regularNormPullSystem G A f).completion

@[simp] theorem regularNormCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : A.obj X) :
    regularNormCompletionPush G A f (regularNormCompletionMap G A X a) =
      regularNormCompletionMap G A Y (A.push f a) :=
  (regularNormPushSystem G A f).completion_toCompletion a

@[simp] theorem regularNormCompletionPull_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : A.obj Y) :
    regularNormCompletionPull G A f (regularNormCompletionMap G A Y a) =
      regularNormCompletionMap G A X (A.pull f a) :=
  (regularNormPullSystem G A f).completion_toCompletion a

theorem regularNormCompletionPush_id (A : GModulation G) (X : BSet G) :
    regularNormCompletionPush G A (𝟙 X) = AddMonoidHom.id _ := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push (𝟙 X)) _) (x.1 N) = x.1 N
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.push_id, AddMonoidHom.id_apply]

theorem regularNormCompletionPull_id (A : GModulation G) (X : BSet G) :
    regularNormCompletionPull G A (𝟙 X) = AddMonoidHom.id _ := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.pull (𝟙 X)) _) (x.1 N) = x.1 N
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.pull_id, AddMonoidHom.id_apply]

theorem regularNormCompletionPush_comp (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    regularNormCompletionPush G A (f ≫ g) =
      (regularNormCompletionPush G A g).comp (regularNormCompletionPush G A f) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push (f ≫ g)) _) (x.1 N) =
    (QuotientAddGroup.map _ _ (A.push g) _)
      ((QuotientAddGroup.map _ _ (A.push f) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.push_comp, AddMonoidHom.comp_apply]

theorem regularNormCompletionPull_comp (A : GModulation G)
    {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    regularNormCompletionPull G A (f ≫ g) =
      (regularNormCompletionPull G A f).comp (regularNormCompletionPull G A g) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.pull (f ≫ g)) _) (x.1 N) =
    (QuotientAddGroup.map _ _ (A.pull f) _)
      ((QuotientAddGroup.map _ _ (A.pull g) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simpa only [QuotientAddGroup.map_mk, A.pull_comp, AddMonoidHom.comp_apply]

theorem regularNormCompletion_mackey (A : GModulation G)
    {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) :
    (regularNormCompletionPush G A f').comp (regularNormCompletionPull G A g') =
      (regularNormCompletionPull G A g).comp (regularNormCompletionPush G A f) := by
  ext x N
  change (QuotientAddGroup.map _ _ (A.push f') _)
      ((QuotientAddGroup.map _ _ (A.pull g') _) (x.1 N)) =
    (QuotientAddGroup.map _ _ (A.pull g) _)
      ((QuotientAddGroup.map _ _ (A.push f) _) (x.1 N))
  induction x.1 N using QuotientAddGroup.induction_on with
  | _ a =>
    simp only [QuotientAddGroup.map_mk]
    exact congrArg (fun b : A.obj Y' => QuotientAddGroup.mk b)
      (congrArg (fun m => m a) (A.mackey g' f' f g h))

/-- Regular covers preserve disjoint-union diagrams of finite `G`-sets. -/
theorem regularIsDisjointUnion (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    IsDisjointUnion G (regularCover G N X) (regularCover G N Y)
      (regularCover G N Z) (regularMap G N i) (regularMap G N j) := by
  rcases h with ⟨hi, hj, hcover, hdisj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hp : (a.1, i.1 a.2) = (b.1, i.1 b.2) := hab
    exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.1) hp)
      (hi (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.2) hp))
  · intro a b hab
    have hp : (a.1, j.1 a.2) = (b.1, j.1 b.2) := hab
    exact Prod.ext (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.1) hp)
      (hj (congrArg (fun z : (G ⧸ N.toSubgroup) × Z.carrier => z.2) hp))
  · intro z
    rcases hcover z.2 with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨(z.1, x), Prod.ext rfl hx⟩
    · exact Or.inr ⟨(z.1, y), Prod.ext rfl hy⟩
  · intro a b hab
    exact hdisj a.2 b.2 (congrArg Prod.snd hab)

theorem regularNorm_mem_iff (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) (b : A.obj Z) :
    b ∈ regularNormSubgroup G A N Z ↔
      A.pull i b ∈ regularNormSubgroup G A N X ∧
      A.pull j b ∈ regularNormSubgroup G A N Y := by
  have hi := A.mackey (regularMap G N i) (regularProjection G N X)
    (regularProjection G N Z) i (regularSquareSwap G N i)
  have hj := A.mackey (regularMap G N j) (regularProjection G N Y)
    (regularProjection G N Z) j (regularSquareSwap G N j)
  have hbase := A.additive i j h
  have hreg := A.additive (regularMap G N i) (regularMap G N j)
    (regularIsDisjointUnion G N i j h)
  constructor
  · rintro ⟨c, rfl⟩
    constructor
    · refine ⟨A.pull (regularMap G N i) c, ?_⟩
      exact congrArg (fun m => m c) hi
    · refine ⟨A.pull (regularMap G N j) c, ?_⟩
      exact congrArg (fun m => m c) hj
  · rintro ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
    obtain ⟨c, hc⟩ := hreg.2 (cx, cy)
    refine ⟨c, ?_⟩
    apply hbase.1
    apply Prod.ext
    · calc
        A.pull i ((A.push (regularProjection G N Z)) c) =
          A.push (regularProjection G N X) (A.pull (regularMap G N i) c) :=
            congrArg (fun m => m c) hi.symm
        _ = A.push (regularProjection G N X) cx := by
          exact congrArg (A.push (regularProjection G N X)) (congrArg Prod.fst hc)
        _ = A.pull i b := hcx
    · calc
        A.pull j ((A.push (regularProjection G N Z)) c) =
          A.push (regularProjection G N Y) (A.pull (regularMap G N j) c) :=
            congrArg (fun m => m c) hj.symm
        _ = A.push (regularProjection G N Y) cy := by
          exact congrArg (A.push (regularProjection G N Y)) (congrArg Prod.snd hc)
        _ = A.pull j b := hcy

/-- The two restriction maps identify each regular norm quotient of a disjoint
union with the product of the quotients of its summands. -/
noncomputable def regularLevelPair (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    (A.obj Z ⧸ regularNormSubgroup G A N Z) →+
      (A.obj X ⧸ regularNormSubgroup G A N X) ×
      (A.obj Y ⧸ regularNormSubgroup G A N Y) :=
  ((regularNormPullSystem G A i).level (OrderDual.toDual N)).prod
    ((regularNormPullSystem G A j).level (OrderDual.toDual N))

theorem regularLevelPair_bijective (A : GModulation G) (N : OpenNormalSubgroup G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (regularLevelPair G A N i j h) := by
  have hbase := A.additive i j h
  have hnorm := regularNorm_mem_iff G A N i j h
  constructor
  · intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b =>
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        apply (hnorm (a - b)).2
        constructor
        · rw [map_sub]
          apply QuotientAddGroup.eq_iff_sub_mem.mp
          exact congrArg Prod.fst hab
        · rw [map_sub]
          apply QuotientAddGroup.eq_iff_sub_mem.mp
          exact congrArg Prod.snd hab
  · intro q
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective
      (regularNormSubgroup G A N X) q.1
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective
      (regularNormSubgroup G A N Y) q.2
    obtain ⟨z, hz⟩ := hbase.2 (x, y)
    refine ⟨QuotientAddGroup.mk z, ?_⟩
    apply Prod.ext
    · exact (congrArg QuotientAddGroup.mk (congrArg Prod.fst hz)).trans hx
    · exact (congrArg QuotientAddGroup.mk (congrArg Prod.snd hz)).trans hy

/-- The quotient-level pair commutes with refinement. -/
theorem regularLevelPair_transition (A : GModulation G)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j)
    (q : (regularNormSystem G A Z).Level (OrderDual.toDual M)) :
    regularLevelPair G A N i j h
      ((regularNormSystem G A Z).transition hMN q) =
      ((regularNormSystem G A X).transition hMN
        (regularLevelPair G A M i j h q).1,
       (regularNormSystem G A Y).transition hMN
        (regularLevelPair G A M i j h q).2) := by
  induction q using QuotientAddGroup.induction_on with
  | _ a => rfl

/-- Restriction of a completed modulation to the two summands. -/
noncomputable def regularCompletionPair (A : GModulation G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z) :
    regularNormCompletion G A Z →+
      regularNormCompletion G A X × regularNormCompletion G A Y :=
  (regularNormCompletionPull G A i).prod
    (regularNormCompletionPull G A j)

theorem regularCompletionPair_bijective (A : GModulation G)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsDisjointUnion G X Y Z i j) :
    Function.Bijective (regularCompletionPair G A i j) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext N
    apply (regularLevelPair_bijective G A N.ofDual i j h).1
    exact Prod.ext (congrArg (fun q => q.1.1 N) hab)
      (congrArg (fun q => q.2.1 N) hab)
  · intro q
    let z : ∀ N : OrderDual (OpenNormalSubgroup G),
        (regularNormSystem G A Z).Level N := fun N =>
      Classical.choose ((regularLevelPair_bijective G A N.ofDual i j h).2
        (q.1.1 N, q.2.1 N))
    have hz (N : OrderDual (OpenNormalSubgroup G)) :
        regularLevelPair G A N.ofDual i j h (z N) =
          (q.1.1 N, q.2.1 N) :=
      Classical.choose_spec ((regularLevelPair_bijective G A N.ofDual i j h).2
        (q.1.1 N, q.2.1 N))
    have hcompat : (fun N => z N) ∈ (regularNormSystem G A Z).compatible := by
      intro N M hNM
      apply (regularLevelPair_bijective G A N.ofDual i j h).1
      rw [show regularLevelPair G A N.ofDual i j h
          ((regularNormSystem G A Z).transition hNM (z M)) =
          ((regularNormSystem G A X).transition hNM
            (regularLevelPair G A M.ofDual i j h (z M)).1,
           (regularNormSystem G A Y).transition hNM
            (regularLevelPair G A M.ofDual i j h (z M)).2) from
        regularLevelPair_transition G A M.ofDual N.ofDual hNM i j h (z M), hz M, hz N]
      exact Prod.ext (q.1.2 hNM) (q.2.2 hNM)
    refine ⟨⟨z, hcompat⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext N
    · exact congrArg Prod.fst (hz N)
    · exact congrArg Prod.snd (hz N)

/-- The regular-cover norm completion is a modulation on all finite `G`-sets. -/
noncomputable def regularNormCompletionModulation (A : GModulation G) :
    GModulation G where
  obj X := AddCommGrpCat.of (regularNormCompletion G A X)
  pull f := regularNormCompletionPull G A f
  push f := regularNormCompletionPush G A f
  pull_id X := regularNormCompletionPull_id G A X
  push_id X := regularNormCompletionPush_id G A X
  pull_comp f g := regularNormCompletionPull_comp G A f g
  push_comp f g := regularNormCompletionPush_comp G A f g
  additive i j h := regularCompletionPair_bijective G A i j h
  mackey g' f' f g h := regularNormCompletion_mackey G A g' f' f g h

/-- The canonical maps into regular-cover completion preserve pull and push. -/
noncomputable def regularNormCompletionHom (A : GModulation G) :
    GModulationHom G A (regularNormCompletionModulation G A) where
  app X := regularNormCompletionMap G A X
  natural_pull := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact (regularNormCompletionPull_map G A f a).symm
  natural_push := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact (regularNormCompletionPush_map G A f a).symm

/-- For a connected `X` fixed by `N`, the regular cover retracts over `X`
onto any pointed orbit cover `G/N → X`. -/
noncomputable def regularConnectedRetract (N : OpenNormalSubgroup G)
    (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularCover G N X ⟶ quotObj G N.toSubgroup N.isOpen := by
  letI : MulAction (G ⧸ N.toSubgroup) X.carrier := quotientAction G N.toSubgroup X hN
  have horbit (y : X.carrier) : ∃ q : G ⧸ N.toSubgroup, q • x = y := by
    obtain ⟨g, hg⟩ := hX.2 x y
    exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩
  let s : X.carrier → G ⧸ N.toSubgroup := fun y => Classical.choose (horbit y)
  have hs (y : X.carrier) : s y • x = y := Classical.choose_spec (horbit y)
  let r : (G ⧸ N.toSubgroup) × X.carrier → G ⧸ N.toSubgroup :=
    fun p => p.1 * s (p.1⁻¹ • p.2)
  refine ⟨r, ?_⟩
  intro g p
  change r ((QuotientGroup.mk g) * p.1, g • p.2) =
    (QuotientGroup.mk g) * r p
  have hact : g • p.2 = (QuotientGroup.mk g : G ⧸ N.toSubgroup) • p.2 := by
    exact (quotientAction_mk G N.toSubgroup X hN g p.2).symm
  rw [hact]
  dsimp [r]
  simp only [mul_inv_rev, mul_smul, inv_smul_smul, mul_assoc]

theorem regularConnectedRetract_comm (N : OpenNormalSubgroup G)
    (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularConnectedRetract G N X hX hN x ≫
        quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x)) =
      regularProjection G N X := by
  apply Subtype.ext
  funext p
  change quotientPointMap G N.toSubgroup x
      (hN.trans (actionKernel_le_stabilizer G X x))
      ((regularConnectedRetract G N X hX hN x).1 p) = p.2
  letI : MulAction (G ⧸ N.toSubgroup) X.carrier := quotientAction G N.toSubgroup X hN
  have hmap (q : G ⧸ N.toSubgroup) (y : X.carrier) :
      quotientPointMap G N.toSubgroup y
        (hN.trans (actionKernel_le_stabilizer G X y)) q = q • y := rfl
  rw [hmap]
  unfold regularConnectedRetract
  dsimp
  have hsection : ∀ y : X.carrier,
      (Classical.choose (by
        obtain ⟨g, hg⟩ := hX.2 x y
        exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩ :
        ∃ q : G ⧸ N.toSubgroup, q • x = y)) • x = y := by
    intro y
    exact Classical.choose_spec (by
      obtain ⟨g, hg⟩ := hX.2 x y
      exact ⟨QuotientGroup.mk g, by simpa [quotientAction_mk] using hg⟩ :
        ∃ q : G ⧸ N.toSubgroup, q • x = y)
  rw [mul_smul, hsection, smul_inv_smul]

/-- The pointed orbit cover is a component of the regular cover. -/
def regularConnectedSection (N : OpenNormalSubgroup G) (X : BSet G)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    quotObj G N.toSubgroup N.isOpen ⟶ regularCover G N X :=
  ⟨fun q => (q, quotientPointMap G N.toSubgroup x
      (hN.trans (actionKernel_le_stabilizer G X x)) q), by
    intro g q
    apply Prod.ext
    · rfl
    · exact (quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x))).2 g q⟩

theorem regularConnectedSection_comm (N : OpenNormalSubgroup G) (X : BSet G)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularConnectedSection G N X hN x ≫ regularProjection G N X =
      quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x)) := by
  apply Subtype.ext
  funext q
  rfl

/-- At a quotient fixing connected `X`, the norm image from the entire
regular cover is exactly the norm image from one pointed orbit component. -/
theorem regularNorm_eq_pointedNorm (A : GModulation G)
    (N : OpenNormalSubgroup G) (X : BSet G) (hX : IsConn G X)
    (hN : N.toSubgroup ≤ actionKernel G X) (x : X.carrier) :
    regularNormSubgroup G A N X =
      (A.push (quotientPointMor G N.toSubgroup N.isOpen x
        (hN.trans (actionKernel_le_stabilizer G X x)))).range := by
  apply le_antisymm
  · rintro b ⟨a, rfl⟩
    refine ⟨A.push (regularConnectedRetract G N X hX hN x) a, ?_⟩
    have hc := congrArg (fun f => A.push f)
      (regularConnectedRetract_comm G N X hX hN x)
    change A.push (regularConnectedRetract G N X hX hN x ≫
        quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x))) =
        A.push (regularProjection G N X) at hc
    rw [A.push_comp] at hc
    exact congrArg (fun f => f a) hc
  · rintro b ⟨a, rfl⟩
    refine ⟨A.push (regularConnectedSection G N X hN x) a, ?_⟩
    have hc := congrArg (fun f => A.push f)
      (regularConnectedSection_comm G N X hN x)
    change A.push (regularConnectedSection G N X hN x ≫ regularProjection G N X) =
        A.push (quotientPointMor G N.toSubgroup N.isOpen x
          (hN.trans (actionKernel_le_stabilizer G X x))) at hc
    rw [A.push_comp] at hc
    exact congrArg (fun f => f a) hc

/-- A finite normal quotient simultaneously trivializing a connected base
and any given Galois cover. -/
noncomputable def coverKernel (X : BSet G) {c : NormCover G X} :
    OpenNormalSubgroup G :=
  { toOpenSubgroup :=
      { toSubgroup := commonActionKernel G c X
        isOpen' := commonActionKernel_isOpen G c }
    isNormal' := inferInstance }

theorem coverKernel_le_base (X : BSet G) {c : NormCover G X} :
    (coverKernel G X (c := c)).toSubgroup ≤ actionKernel G X :=
  inf_le_left

theorem coverKernel_le_source (X : BSet G) {c : NormCover G X} :
    (coverKernel G X (c := c)).toSubgroup ≤ actionKernel G c.source :=
  inf_le_right

/-- The regular norm subgroup at the common action kernel lies inside the
norm image of any connected Galois cover. -/
theorem regularNorm_le_coverNorm (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (c : NormCover G X) :
    regularNormSubgroup G A (coverKernel G X (c := c)) X ≤
      normSubgroup G A c := by
  let N := coverKernel G X (c := c)
  let x := Classical.choice hX.1
  have hx : N.toSubgroup ≤ MulAction.stabilizer G x :=
    (coverKernel_le_base G X (c := c)).trans
      (actionKernel_le_stabilizer G X x)
  let f : quotObj G N.toSubgroup N.isOpen ⟶ c.source :=
    quotientPointMor G N.toSubgroup N.isOpen (c.pointAbove G x)
      ((coverKernel_le_source G X (c := c)).trans
        (actionKernel_le_stabilizer G c.source (c.pointAbove G x)))
  have hf : f ≫ c.map = quotientPointMor G N.toSubgroup N.isOpen x hx := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change c.map.1 (g • c.pointAbove G x) = g • x
      rw [c.map.2, c.map_pointAbove]
  rw [regularNorm_eq_pointedNorm G A N X hX (coverKernel_le_base G X (c := c)) x]
  rintro b ⟨a, rfl⟩
  refine ⟨A.push f a, ?_⟩
  have hp := congrArg (fun m => A.push m) hf
  change A.push (f ≫ c.map) = A.push (quotientPointMor G N.toSubgroup N.isOpen x hx) at hp
  rw [A.push_comp] at hp
  exact congrArg (fun m => m a) hp

/-- The open normal action kernel of a finite `G`-set. -/
def actionKernelOpenNormal (X : BSet G) : OpenNormalSubgroup G :=
  { toOpenSubgroup :=
      { toSubgroup := actionKernel G X
        isOpen' := actionKernel_isOpen G X }
    isNormal' := inferInstance }

/-- A pointed Galois cover associated to an open normal subgroup fixing `X`. -/
noncomputable def pointedNormCover (X : BSet G) (hX : IsConn G X)
    (N : OpenNormalSubgroup G) (hN : N.toSubgroup ≤ actionKernel G X) :
    NormCover G X :=
  let x := Classical.choice hX.1
  { source := quotObj G N.toSubgroup N.isOpen
    map := quotientPointMor G N.toSubgroup N.isOpen x
      (hN.trans (actionKernel_le_stabilizer G X x))
    galois := quotientPointMor_isGalois G N.toSubgroup N.isOpen hX x
      (hN.trans (actionKernel_le_stabilizer G X x)) }

/-- Every regular norm quotient is refined by a connected pointed Galois
cover, after intersecting its subgroup with the action kernel of `X`. -/
theorem pointedNorm_le_regularNorm (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (N : OpenNormalSubgroup G) :
    normSubgroup G A (pointedNormCover G X hX
      (N ⊓ actionKernelOpenNormal G X) (by
        exact inf_le_right)) ≤ regularNormSubgroup G A N X := by
  let M := N ⊓ actionKernelOpenNormal G X
  have hM : M.toSubgroup ≤ actionKernel G X := inf_le_right
  have hMN : M ≤ N := inf_le_left
  change (A.push (pointedNormCover G X hX M hM).map).range ≤
    regularNormSubgroup G A N X
  rw [show (A.push (pointedNormCover G X hX M hM).map).range =
      regularNormSubgroup G A M X from
    (regularNorm_eq_pointedNorm G A M X hX hM (Classical.choice hX.1)).symm]
  exact regularNormSubgroup_antitone G A M N hMN X

/-- Evaluation of a regular norm family at the common-kernel refinement of
each connected Galois cover. -/
noncomputable def regularToConnectedSystem (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    QuotientSystem.Hom (regularNormSystem G A X)
      (normQuotientSystem G A X) where
  index c := OrderDual.toDual (coverKernel G X (c := c))
  index_mono := by
    intro c d hcd
    exact commonActionKernel_antitone G (X := X) hcd
  map := AddMonoidHom.id _
  respects := by
    intro c
    change regularNormSubgroup G A (coverKernel G X (c := c)) X ≤
      (normSubgroup G A c).comap (AddMonoidHom.id _)
    exact regularNorm_le_coverNorm G A X hX c

noncomputable def regularToConnected (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    regularNormCompletion G A X →+ normCompletion G A X :=
  (regularToConnectedSystem G A X hX).completion

@[simp] theorem regularToConnected_map (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    regularToConnected G A X hX (regularNormCompletionMap G A X a) =
      normCompletionMap G A X a :=
  (regularToConnectedSystem G A X hX).completion_toCompletion a

theorem pointedNormCover_refines (X : BSet G) (hX : IsConn G X)
    (M N : OpenNormalSubgroup G) (hMN : M ≤ N)
    (hM : M.toSubgroup ≤ actionKernel G X)
    (hN : N.toSubgroup ≤ actionKernel G X) :
    pointedNormCover G X hX N hN ≤ pointedNormCover G X hX M hM := by
  let f : (pointedNormCover G X hX M hM).source ⟶
      (pointedNormCover G X hX N hN).source :=
    ⟨QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id G)
      (by simpa using hMN), by
      intro g q
      induction q using QuotientGroup.induction_on with
      | _ a => rfl⟩
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ a => rfl

/-- The pointed-cover refinement indexed by all regular quotients. -/
noncomputable def pointedIndex (X : BSet G) (hX : IsConn G X)
    (N : OrderDual (OpenNormalSubgroup G)) : NormCover G X :=
  pointedNormCover G X hX
    (N.ofDual ⊓ actionKernelOpenNormal G X) inf_le_right

theorem pointedIndex_mono (X : BSet G) (hX : IsConn G X) :
    Monotone (pointedIndex G X hX) := by
  intro N M hNM
  exact pointedNormCover_refines G X hX
    (M.ofDual ⊓ actionKernelOpenNormal G X)
    (N.ofDual ⊓ actionKernelOpenNormal G X)
    (inf_le_inf_right _ hNM) inf_le_right inf_le_right

/-- Evaluation of a connected Galois norm family on pointed covers refining
each regular quotient. -/
noncomputable def connectedToRegularSystem (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    QuotientSystem.Hom (normQuotientSystem G A X)
      (regularNormSystem G A X) where
  index := pointedIndex G X hX
  index_mono := pointedIndex_mono G X hX
  map := AddMonoidHom.id _
  respects := by
    intro N
    change normSubgroup G A (pointedIndex G X hX N) ≤
      (regularNormSubgroup G A N.ofDual X).comap (AddMonoidHom.id _)
    exact pointedNorm_le_regularNorm G A X hX N.ofDual

noncomputable def connectedToRegular (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    normCompletion G A X →+ regularNormCompletion G A X :=
  (connectedToRegularSystem G A X hX).completion

@[simp] theorem connectedToRegular_map (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) (a : A.obj X) :
    connectedToRegular G A X hX (normCompletionMap G A X a) =
      regularNormCompletionMap G A X a :=
  (connectedToRegularSystem G A X hX).completion_toCompletion a

theorem actionKernel_quotient_le (N : OpenNormalSubgroup G) :
    actionKernel G (quotObj G N.toSubgroup N.isOpen) ≤ N.toSubgroup := by
  intro g hg
  have hfix : ∀ q : (quotObj G N.toSubgroup N.isOpen).carrier, g • q = q := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hg
  have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) = 1 := by
    have hs := hfix (QuotientGroup.mk (1 : G))
    have hact : g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
        QuotientGroup.mk g := by
      calc
        g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
            QuotientGroup.mk (g • (1 : G)) :=
          MulAction.Quotient.smul_mk N.toSubgroup g 1
        _ = QuotientGroup.mk g := by simp
    change g • (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) =
      (QuotientGroup.mk (1 : G) : G ⧸ N.toSubgroup) at hs
    rw [hact] at hs
    simpa using hs
  exact (QuotientGroup.eq_one_iff g).mp hq

theorem coverKernel_pointed_le (X : BSet G) (hX : IsConn G X)
    (N : OpenNormalSubgroup G) :
    coverKernel G X (c := pointedIndex G X hX (OrderDual.toDual N)) ≤ N := by
  have hsource := coverKernel_le_source G X
    (c := pointedIndex G X hX (OrderDual.toDual N))
  have hq := actionKernel_quotient_le G (N ⊓ actionKernelOpenNormal G X)
  exact hsource.trans (hq.trans inf_le_left)

theorem connectedToRegular_regularToConnected (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    (connectedToRegular G A X hX).comp (regularToConnected G A X hX) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext N
  let C := coverKernel G X (c := pointedIndex G X hX N)
  have hNC : N ≤ OrderDual.toDual C := coverKernel_pointed_le G X hX N.ofDual
  calc
    ((connectedToRegular G A X hX) ((regularToConnected G A X hX) a)).1 N =
        (regularNormSystem G A X).transition hNC (a.1 (OrderDual.toDual C)) := by
      change ((connectedToRegularSystem G A X hX).level N)
          (((regularToConnectedSystem G A X hX).level (pointedIndex G X hX N))
            (a.1 (OrderDual.toDual C))) =
        (regularNormSystem G A X).transition hNC (a.1 (OrderDual.toDual C))
      induction a.1 (OrderDual.toDual C) using QuotientAddGroup.induction_on with
      | _ b =>
        change (QuotientAddGroup.mk ((AddMonoidHom.id _) b) :
            (regularNormSystem G A X).Level N) = QuotientAddGroup.mk b
        rfl
    _ = a.1 N := a.2 hNC

theorem pointedIndex_coverKernel_refines (X : BSet G) (hX : IsConn G X)
    (c : NormCover G X) :
    c ≤ pointedIndex G X hX
      (OrderDual.toDual (coverKernel G X (c := c))) := by
  let M := coverKernel G X (c := c) ⊓ actionKernelOpenNormal G X
  let x := Classical.choice hX.1
  have hMX : M.toSubgroup ≤ actionKernel G X := inf_le_right
  have hMC : M.toSubgroup ≤ actionKernel G c.source :=
    (inf_le_left).trans (coverKernel_le_source G X (c := c))
  let f : (pointedIndex G X hX
      (OrderDual.toDual (coverKernel G X (c := c)))).source ⟶ c.source :=
    quotientPointMor G M.toSubgroup M.isOpen (c.pointAbove G x)
      (hMC.trans (actionKernel_le_stabilizer G c.source (c.pointAbove G x)))
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change c.map.1 (g • c.pointAbove G x) = g • x
    rw [c.map.2, c.map_pointAbove]

theorem regularToConnected_connectedToRegular (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    (regularToConnected G A X hX).comp (connectedToRegular G A X hX) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext c
  let N := coverKernel G X (c := c)
  let p := pointedIndex G X hX (OrderDual.toDual N)
  have hcp : c ≤ p := pointedIndex_coverKernel_refines G X hX c
  calc
    ((regularToConnected G A X hX) ((connectedToRegular G A X hX) a)).1 c =
        (normQuotientSystem G A X).transition hcp (a.1 p) := by
      change ((regularToConnectedSystem G A X hX).level c)
          (((connectedToRegularSystem G A X hX).level (OrderDual.toDual N))
            (a.1 p)) =
        (normQuotientSystem G A X).transition hcp (a.1 p)
      induction a.1 p using QuotientAddGroup.induction_on with
      | _ b =>
        change (QuotientAddGroup.mk ((AddMonoidHom.id _) b) :
            (normQuotientSystem G A X).Level c) = QuotientAddGroup.mk b
        rfl
    _ = a.1 c := a.2 hcp

/-- On a connected object, regular-cover completion is canonically the
inverse limit over all connected Galois covers. -/
noncomputable def regularConnectedEquiv (A : GModulation G)
    (X : BSet G) (hX : IsConn G X) :
    regularNormCompletion G A X ≃+ normCompletion G A X where
  toFun := regularToConnected G A X hX
  invFun := connectedToRegular G A X hX
  left_inv a := by
    have h := congrArg (fun f : regularNormCompletion G A X →+
        regularNormCompletion G A X => f a)
      (connectedToRegular_regularToConnected G A X hX)
    exact h
  right_inv a := by
    have h := congrArg (fun f : normCompletion G A X →+
        normCompletion G A X => f a)
      (regularToConnected_connectedToRegular G A X hX)
    exact h
  map_add' := map_add (regularToConnected G A X hX)

end LeanNTBench.ClassField.Sec6B.IV_6_ex20

end NT0319ConstructionInline39

/- Inlined with attribution from solutions/Neukirch_ANT_IV_6_Ex14.lean. -/
section NT0319CompletionProof
/- @problem
id:          NT-0313
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex14
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/323
upstream:
reviewed_by:
defects:
-/

namespace Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14

open CategoryTheory LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

open LeanNTBench.LocalField

section Systems
variable {D E F : Type*} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
variable {S : QuotientSystem D I} {T : QuotientSystem E J} {U : QuotientSystem F K}

private def systemComp (H : QuotientSystem.Hom T U) (F : QuotientSystem.Hom S T) :
    QuotientSystem.Hom S U where
  index k := F.index (H.index k)
  index_mono := F.index_mono.comp H.index_mono
  map := H.map.comp F.map
  respects k := fun _ ha => H.respects k (F.respects (H.index k) ha)

private theorem systemComp_apply (H : QuotientSystem.Hom T U)
    (F : QuotientSystem.Hom S T) (a : S.Completion) :
    (systemComp H F).completion a = H.completion (F.completion a) := by
  apply Subtype.ext
  funext k
  change (systemComp H F).level k (a.1 (F.index (H.index k))) =
    H.level k (F.level (H.index k) (a.1 (F.index (H.index k))))
  induction a.1 (F.index (H.index k)) using QuotientAddGroup.induction_on with
  | _ x => rfl

private theorem system_map_ext
    (F H : QuotientSystem.Hom S T) (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (hmap : F.map = H.map) (a : S.Completion) :
    F.completion a = H.completion a := by
  apply Subtype.ext
  funext j
  obtain ⟨k, hF, hH⟩ := hdir (F.index j) (H.index j)
  change F.level j (a.1 (F.index j)) = H.level j (a.1 (H.index j))
  rw [← a.2 hF, ← a.2 hH]
  induction a.1 k using QuotientAddGroup.induction_on with
  | _ x =>
    simp only [QuotientSystem.transition_mk, QuotientSystem.Hom.level_mk, hmap]

end Systems

/-- Neukirch IV.6 Exercise 14 (p. 308). The norm completion of a modulation
is again a modulation. On connected objects it is the actual inverse limit
of quotients by Galois norm images. The canonical map, pull and push must
agree with the actual maps of compatible quotient families, so arbitrary
unrelated modulation operations do not satisfy the statement.
The ambient profinite group is the one fixed in Chapter IV. -/
theorem statement (A : GModulation G) :
    ∃ (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat),
      IsUniversalNormCompletion G A Ahat cmpl := by
  refine ⟨regularNormCompletionModulation G A, regularNormCompletionHom G A, ?_⟩
  refine ⟨regularConnectedEquiv G A, ?_, ?_, ?_⟩
  · intro X hX a
    exact regularToConnected_map G A X hX a
  · intro X Y hX hY f a
    change (regularToConnectedSystem G A X hX).completion
      ((regularNormPullSystem G A f).completion a) =
        (normPullSystemHom G A f hX hY).completion
          ((regularToConnectedSystem G A Y hY).completion a)
    rw [← systemComp_apply, ← systemComp_apply]
    apply system_map_ext
    · intro i j
      exact ⟨i ⊔ j, le_sup_left, le_sup_right⟩
    · rfl
  · intro X Y hX hY f a
    change (regularToConnectedSystem G A Y hY).completion
      ((regularNormPushSystem G A f).completion a) =
        (normPushSystemHom G A f (canonicalPushRefinement G f hX)).completion
          ((regularToConnectedSystem G A X hX).completion a)
    rw [← systemComp_apply, ← systemComp_apply]
    apply system_map_ext
    · intro i j
      exact ⟨i ⊔ j, le_sup_left, le_sup_right⟩
    · rfl

end Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14

end NT0319CompletionProof

/-! NT0319 round 3: verified partial development. This file contains no
proof of the exact Ex20 benchmark. It gives a conditional obstruction
whose missing premise is the existence of the valued base model.
Reused proof attributions are preserved below. -/

/-! Preserving every original valuation/cyclic-test hypothesis under the
fixed-point augmentation. Product arguments reused inline from
NT0318R4ProductModulation.lean and NT0318R4ProductHyp18.lean.
This is conditional on a valued base model; it is not a full countermodel. -/

/-! NT0319 round 3. Inline reuse of the round-2 fixed-point Mackey construction,
the round-3 fiber-action lemma, and the finite permutation rank-nullity proof.
This is a diagnostic modulation; no benchmark counterexample is claimed. -/



/-! A diagnostic finite Mackey functor for the NT0319 perfect-deck route.
Its values are functions on points fixed by a chosen subgroup. -/

namespace NT0319R2FixedPointMackey
open LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

def FixedPoint (P : Subgroup G) (X : BSet G) :=
  {x : X.carrier // ∀ p : P, (p : G) • x = x}

instance fixedPointFinite (P : Subgroup G) (X : BSet G) :
    Finite (FixedPoint P X) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance fixedPointFintype (P : Subgroup G) (X : BSet G) :
    Fintype (FixedPoint P X) := Fintype.ofFinite _

def fixedMap (P : Subgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    FixedPoint P X → FixedPoint P Y := fun x =>
  ⟨f.1 x.1, fun p => by
    calc
      (p : G) • f.1 x.1 = f.1 ((p : G) • x.1) := (f.2 p x.1).symm
      _ = f.1 x.1 := congrArg f.1 (x.2 p)⟩

noncomputable def pull (P : Subgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    (FixedPoint P Y → ZMod 2) →+ (FixedPoint P X → ZMod 2) where
  toFun a x := a (fixedMap P f x)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

noncomputable def push (P : Subgroup G) {X Y : BSet G} (f : X ⟶ Y) :
    (FixedPoint P X → ZMod 2) →+ (FixedPoint P Y → ZMod 2) where
  toFun a y := by
    classical
    exact ∑ x : FixedPoint P X, if fixedMap P f x = y then a x else 0
  map_zero' := by
    classical
    ext y
    simp
  map_add' a b := by
    classical
    ext y
    change (∑ x : FixedPoint P X,
      if fixedMap P f x = y then a x + b x else 0) =
        (∑ x : FixedPoint P X, if fixedMap P f x = y then a x else 0) +
        ∑ x : FixedPoint P X, if fixedMap P f x = y then b x else 0
    rw [← Finset.sum_add_distrib]
    congr 1
    funext x
    by_cases h : fixedMap P f x = y <;> simp [h]

theorem fixedMap_comp (P : Subgroup G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    fixedMap P (f ≫ g) = (fixedMap P g) ∘ (fixedMap P f) := by
  funext x
  apply Subtype.ext
  rfl

private noncomputable def fixedFiberEquiv {X Y X' Y' : BSet G}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : IsCartesianSq G X Y X' Y' g' f' f g) (P : Subgroup G)
    (y : FixedPoint P Y') :
    {w : FixedPoint P X' // fixedMap P f' w = y} ≃
      {x : FixedPoint P X // fixedMap P f x = fixedMap P g y} where
  toFun w := by
    refine ⟨fixedMap P g' w.1, ?_⟩
    apply Subtype.ext
    calc
      f.1 (g'.1 w.1.1) = g.1 (f'.1 w.1.1) := h.1 w.1.1
      _ = g.1 y.1 := congrArg g.1 (congrArg Subtype.val w.2)
  invFun x := by
    classical
    have hxy : f.1 x.1.1 = g.1 y.1 := congrArg Subtype.val x.2
    let hu := h.2 x.1.1 y.1 hxy
    let w := hu.choose
    have hwfix : ∀ p : P, (p : G) • w = w := by
      intro p
      exact hu.choose_spec.2 ((p : G) • w) ⟨(by
        calc
          g'.1 ((p : G) • w) = (p : G) • g'.1 w := g'.2 p w
          _ = (p : G) • x.1.1 := congrArg (fun z => (p : G) • z) hu.choose_spec.1.1
          _ = x.1.1 := x.1.2 p), (by
        calc
          f'.1 ((p : G) • w) = (p : G) • f'.1 w := f'.2 p w
          _ = (p : G) • y.1 := congrArg (fun z => (p : G) • z) hu.choose_spec.1.2
          _ = y.1 := y.2 p)⟩
    refine ⟨⟨w, hwfix⟩, ?_⟩
    apply Subtype.ext
    exact hu.choose_spec.1.2
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    have hu := h.2 (g'.1 w.1.1) y.1 (by
      calc
        f.1 (g'.1 w.1.1) = g.1 (f'.1 w.1.1) := h.1 w.1.1
        _ = g.1 y.1 := congrArg g.1 (congrArg Subtype.val w.2))
    exact (hu.choose_spec.2 w.1.1 ⟨rfl, congrArg Subtype.val w.2⟩).symm
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (h.2 x.1.1 y.1 (congrArg Subtype.val x.2)).choose_spec.1.1

private theorem sum_double_fiber {α β γ M : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [DecidableEq γ] [AddCommMonoid M] (f : α → β) (g : β → γ)
    (a : α → M) (z : γ) :
    (∑ y : β, if g y = z then ∑ x : α, if f x = y then a x else 0 else 0) =
      ∑ x : α, if g (f x) = z then a x else 0 := by
  classical
  have hzero (y : β) :
      (if g y = z then ∑ x : α, if f x = y then a x else 0 else 0) =
        ∑ x : α, if g y = z then (if f x = y then a x else 0) else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hzero]
  change (∑ y ∈ (Finset.univ : Finset β),
      ∑ x ∈ (Finset.univ : Finset α),
        if g y = z then if f x = y then a x else 0 else 0) = _
  rw [Finset.sum_comm]
  congr 1
  funext x
  by_cases h : g (f x) = z
  · rw [if_pos h]
    rw [Finset.sum_eq_single (f x)]
    · simp [h]
    · intro y hy hyne
      by_cases hgy : g y = z
      · have hne : f x ≠ y := Ne.symm hyne
        simp [hgy, hne]
      · simp [hgy]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hgy : g y = z
    · have hne : f x ≠ y := by
        intro heq
        apply h
        simpa [heq] using hgy
      simp [hgy, hne]
    · simp [hgy]

theorem push_comp (P : Subgroup G) {X Y Z : BSet G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (push P g).comp (push P f) = push P (f ≫ g) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext z
  change (∑ y ∈ (Finset.univ : Finset (FixedPoint P Y)),
      if fixedMap P g y = z then
        ∑ x ∈ (Finset.univ : Finset (FixedPoint P X)),
          if fixedMap P f x = y then a x else 0 else 0) =
    ∑ x : FixedPoint P X, if fixedMap P (f ≫ g) x = z then a x else 0
  rw [sum_double_fiber (fixedMap P f) (fixedMap P g) a z]
  simp [fixedMap_comp]

theorem pull_injective_of_fixedMap_surjective (P : Subgroup G)
    {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective (fixedMap P f)) :
    Function.Injective (pull P f) := by
  intro a b hab
  funext y
  obtain ⟨x, rfl⟩ := hf y
  have h := congrFun hab x
  simpa [pull] using h

theorem push_surjective_of_fixedMap_surjective (P : Subgroup G)
    {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective (fixedMap P f)) :
    Function.Surjective (push P f) := by
  classical
  intro b
  let s : FixedPoint P Y → FixedPoint P X := fun y => Classical.choose (hf y)
  have hs (y : FixedPoint P Y) : fixedMap P f (s y) = y := Classical.choose_spec (hf y)
  let a : FixedPoint P X → ZMod 2 :=
    fun x => if x = s (fixedMap P f x) then b (fixedMap P f x) else 0
  refine ⟨a, ?_⟩
  funext y
  change (∑ x : FixedPoint P X, if fixedMap P f x = y then a x else 0) = b y
  rw [Finset.sum_eq_single (s y)]
  · simp [a, hs y]
  · intro x hx hne
    by_cases hxy : fixedMap P f x = y
    · simp [a, hxy, hne]
    · simp [hxy]
  · simp [a, hs y]

noncomputable def modulation (G : Type u) [Group G] [TopologicalSpace G]
    (P : Subgroup G) : GModulation G where
  obj X := AddCommGrpCat.of (FixedPoint P X → ZMod 2)
  pull := pull P
  push := push P
  pull_id X := by
    ext a x
    rfl
  push_id X := by
    classical
    apply AddMonoidHom.ext
    intro a
    funext x
    change (∑ y : FixedPoint P X, if y = x then a y else 0) = a x
    simp
  pull_comp f g := by
    ext a x
    rfl
  push_comp f g := (push_comp P f g).symm
  additive := by
    intro X Y Z i j h
    classical
    let φ : Sum (FixedPoint P X) (FixedPoint P Y) → FixedPoint P Z :=
      Sum.elim (fixedMap P i) (fixedMap P j)
    have hφ : Function.Bijective φ := by
      constructor
      · intro a b hab
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (Subtype.ext (h.1 (congrArg Subtype.val hab)))
          | inr b => exact (h.2.2.2 a.1 b.1 (congrArg Subtype.val hab)).elim
        | inr a =>
          cases b with
          | inl b => exact (h.2.2.2 b.1 a.1 (congrArg Subtype.val hab).symm).elim
          | inr b => exact congrArg Sum.inr (Subtype.ext (h.2.1 (congrArg Subtype.val hab)))
      · intro z
        rcases h.2.2.1 z.1 with ⟨x, hx⟩ | ⟨y, hy⟩
        · have hfix : ∀ p : P, (p : G) • x = x := by
            intro p
            apply h.1
            calc
              i.1 ((p : G) • x) = (p : G) • i.1 x := i.2 p x
              _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hx
              _ = z.1 := z.2 p
              _ = i.1 x := hx.symm
          refine ⟨Sum.inl ⟨x, hfix⟩, ?_⟩
          apply Subtype.ext
          exact hx
        · have hfix : ∀ p : P, (p : G) • y = y := by
            intro p
            apply h.2.1
            calc
              j.1 ((p : G) • y) = (p : G) • j.1 y := j.2 p y
              _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hy
              _ = z.1 := z.2 p
              _ = j.1 y := hy.symm
          refine ⟨Sum.inr ⟨y, hfix⟩, ?_⟩
          apply Subtype.ext
          exact hy
    let e := Equiv.ofBijective φ hφ
    constructor
    · intro a b hab
      funext z
      rcases h.2.2.1 z.1 with ⟨x, hx⟩ | ⟨y, hy⟩
      · have hx' : fixedMap P i ⟨x, by
            intro p
            apply h.1
            calc
              i.1 ((p : G) • x) = (p : G) • i.1 x := i.2 p x
              _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hx
              _ = z.1 := z.2 p
              _ = i.1 x := hx.symm⟩ = z := by
          apply Subtype.ext
          exact hx
        simpa [pull, hx'] using congrFun (congrArg Prod.fst hab) ⟨x, by
          intro p
          apply h.1
          calc
            i.1 ((p : G) • x) = (p : G) • i.1 x := i.2 p x
            _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hx
            _ = z.1 := z.2 p
            _ = i.1 x := hx.symm⟩
      · have hy' : fixedMap P j ⟨y, by
            intro p
            apply h.2.1
            calc
              j.1 ((p : G) • y) = (p : G) • j.1 y := j.2 p y
              _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hy
              _ = z.1 := z.2 p
              _ = j.1 y := hy.symm⟩ = z := by
          apply Subtype.ext
          exact hy
        simpa [pull, hy'] using congrFun (congrArg Prod.snd hab) ⟨y, by
          intro p
          apply h.2.1
          calc
            j.1 ((p : G) • y) = (p : G) • j.1 y := j.2 p y
            _ = (p : G) • z.1 := congrArg (fun w : Z.carrier => (p : G) • w) hy
            _ = z.1 := z.2 p
            _ = j.1 y := hy.symm⟩
    · rintro ⟨a, b⟩
      let c : FixedPoint P Z → ZMod 2 := fun z => Sum.elim a b (e.symm z)
      refine ⟨c, ?_⟩
      apply Prod.ext
      · funext x
        change Sum.elim a b (e.symm (e (Sum.inl x))) = a x
        rw [Equiv.symm_apply_apply]
        rfl
      · funext y
        change Sum.elim a b (e.symm (e (Sum.inr y))) = b y
        rw [Equiv.symm_apply_apply]
        rfl
  mackey := by
    intro X Y X' Y' g' f' f g h
    classical
    apply AddMonoidHom.ext
    intro a
    funext y
    change (∑ w : FixedPoint P X',
        if fixedMap P f' w = y then a (fixedMap P g' w) else 0) =
      ∑ x : FixedPoint P X,
        if fixedMap P f x = fixedMap P g y then a x else 0
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun w _ => fixedMap P g' w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      apply Subtype.ext
      calc
        f.1 (g'.1 w.1) = g.1 (f'.1 w.1) := h.1 w.1
        _ = g.1 y.1 := congrArg g.1 (congrArg Subtype.val hw)
    · intro w hw w' hw' heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      apply Subtype.ext
      have hxy : f.1 (g'.1 w.1) = g.1 y.1 := by
        calc
          f.1 (g'.1 w.1) = g.1 (f'.1 w.1) := h.1 w.1
          _ = g.1 y.1 := congrArg g.1 (congrArg Subtype.val hw)
      have hu := h.2 (g'.1 w.1) y.1 hxy
      have hw_eq : f'.1 w.1 = y.1 := congrArg Subtype.val hw
      have hw'_eq : f'.1 w'.1 = y.1 := congrArg Subtype.val hw'
      have hgw : g'.1 w.1 = g'.1 w'.1 := congrArg Subtype.val heq
      have hu₁ := hu.choose_spec.2 w.1 ⟨rfl, hw_eq⟩
      have hu₂ := hu.choose_spec.2 w'.1 ⟨hgw.symm, hw'_eq⟩
      exact hu₁.trans hu₂.symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxy : f.1 x.1 = g.1 y.1 := congrArg Subtype.val hx
      let hu := h.2 x.1 y.1 hxy
      let w := hu.choose
      have hwfix : ∀ p : P, (p : G) • w = w := by
        intro p
        exact hu.choose_spec.2 ((p : G) • w) ⟨(by
          calc
            g'.1 ((p : G) • w) = (p : G) • g'.1 w := g'.2 p w
            _ = (p : G) • x.1 := congrArg (fun z => (p : G) • z) hu.choose_spec.1.1
            _ = x.1 := x.2 p), (by
          calc
            f'.1 ((p : G) • w) = (p : G) • f'.1 w := f'.2 p w
            _ = (p : G) • y.1 := congrArg (fun z => (p : G) • z) hu.choose_spec.1.2
            _ = y.1 := y.2 p)⟩
      let wfp : FixedPoint P X' := ⟨w, hwfix⟩
      have hwfib : fixedMap P f' wfp = y := by
        apply Subtype.ext
        exact hu.choose_spec.1.2
      have hgw : fixedMap P g' wfp = x := by
        apply Subtype.ext
        exact hu.choose_spec.1.1
      refine ⟨wfp, ?_, hgw⟩
      simpa [Finset.mem_filter] using hwfib
    · intro w hw
      rfl

end NT0319R2FixedPointMackey



/-! NT0319 round 3. Direct fiber-action proof, independent of the Ex19 scratch
modules. This is diagnostic algebra, not an Ex20 counterexample. -/
namespace NT0319R3CyclicFixedPoints
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Perfect subgroups act trivially on cyclic Galois fibers over their fixed
points. The proof uses the commutative centralizer of a regular cyclic action. -/
theorem perfect_fixed_lift {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (hc : IsCyclic ↥(deck G f))
    (R : Subgroup G) [Group.IsPerfect R]
    (y : Y.carrier) (hy : ∀ r : R, (r : G) • y = y)
    (a : X.carrier) (ha : f.1 a = y) :
    ∀ r : R, (r : G) • a = a := by
  classical
  let F := {x : X.carrier // f.1 x = y}
  let phi : R →* Equiv.Perm F :=
    { toFun := fun r =>
        { toFun := fun x => ⟨(r : G) • x.1, by rw [f.2, x.2, hy]⟩
          invFun := fun x => ⟨((r⁻¹ : R) : G) • x.1, by rw [f.2, x.2, hy]⟩
          left_inv := fun x => by apply Subtype.ext; exact inv_smul_smul (r : G) x.1
          right_inv := fun x => by apply Subtype.ext; exact smul_inv_smul (r : G) x.1 }
      map_one' := by ext x; exact one_smul G x.1
      map_mul' := fun r s => by ext x; exact mul_smul (r : G) (s : G) x.1 }
  letI : IsCyclic ↥(deck G f) := hc
  letI : CommGroup ↥(deck G f) := IsCyclic.commGroup
  have hcomm (r s : R) (x : F) :
      (r : G) • ((s : G) • x.1) = (s : G) • ((r : G) • x.1) := by
    have hr : f.1 ((r : G) • x.1) = f.1 x.1 := by rw [f.2, x.2, hy]
    have hs : f.1 ((s : G) • x.1) = f.1 x.1 := by rw [f.2, x.2, hy]
    obtain ⟨e, he, hex⟩ := hf.2.2 x.1 ((r : G) • x.1) hr.symm
    obtain ⟨d, hd, hdx⟩ := hf.2.2 x.1 ((s : G) • x.1) hs.symm
    have hed : e (d x.1) = d (e x.1) :=
      congrArg (fun q : ↥(deck G f) => q.1 x.1) (mul_comm (⟨e,he⟩ : ↥(deck G f)) ⟨d,hd⟩)
    calc
      (r : G) • ((s : G) • x.1) = (r : G) • d x.1 := congrArg _ hdx.symm
      _ = d ((r : G) • x.1) := (hd.1 r x.1).symm
      _ = d (e x.1) := congrArg d hex.symm
      _ = e (d x.1) := hed.symm
      _ = e ((s : G) • x.1) := congrArg e hdx
      _ = (s : G) • e x.1 := he.1 s x.1
      _ = (s : G) • ((r : G) • x.1) := congrArg _ hex
  letI : IsMulCommutative phi.range := ⟨⟨by
    rintro ⟨e,r,hr⟩ ⟨d,s,hs⟩
    apply Subtype.ext
    change (e * d : Equiv.Perm F) = d * e
    rw [← hr, ← hs]
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact hcomm r s x⟩⟩
  letI : Group.IsPerfect phi.range := Group.IsPerfect.range phi
  letI : Subsingleton phi.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  intro r
  have hphi : phi r = 1 := congrArg Subtype.val
    (Subsingleton.elim (⟨phi r, r, rfl⟩ : phi.range) 1)
  exact congrArg Subtype.val (congrArg (fun q : Equiv.Perm F => q ⟨a, ha⟩) hphi)

end NT0319R3CyclicFixedPoints


/-! NT0319 round 3: exactness for a finite permutation fiber functor.
This algebra is independent of valuation or a class-formation base. -/
namespace NT0319R3FinitePermutation
open scoped BigOperators
variable {α β K : Type*} [Fintype α] [Fintype β] [Field K]

noncomputable def pull (f : α → β) : (β → K) →ₗ[K] (α → K) :=
  LinearMap.funLeft K K f

noncomputable def push (f : α → β) : (α → K) →ₗ[K] (β → K) where
  toFun a y := by
    classical
    exact ∑ x, if f x = y then a x else 0
  map_add' a b := by
    classical
    ext y
    simp only [Pi.add_apply]
    change (∑ x, if f x = y then a x + b x else 0) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  map_smul' c a := by
    classical
    ext y
    change (∑ x, if f x = y then c * a x else 0) = c * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp

noncomputable def difference (s : Equiv.Perm α) : (α → K) →ₗ[K] (α → K) :=
  pull s - LinearMap.id

theorem pull_injective (f : α → β) (hf : Function.Surjective f) :
    Function.Injective (pull (K := K) f) := by
  intro a b hab
  funext y
  obtain ⟨x, rfl⟩ := hf y
  exact congrFun hab x

theorem push_surjective (f : α → β) (hf : Function.Surjective f) :
    Function.Surjective (push (K := K) f) := by
  classical
  intro b
  let t : β → α := fun y => Classical.choose (hf y)
  have ht (y : β) : f (t y) = y := Classical.choose_spec (hf y)
  let a : α → K := fun x => if x = t (f x) then b (f x) else 0
  refine ⟨a, ?_⟩
  funext y
  change (∑ x, if f x = y then a x else 0) = b y
  rw [Finset.sum_eq_single (t y)]
  · simp [a, ht y]
  · intro x _ hx
    by_cases hxy : f x = y
    · simp [a, hxy, hx]
    · simp [hxy]
  · simp

/-- Invariants of a permutation acting transitively on each fiber are
precisely the functions pulled from the base. -/
theorem difference_ker (f : α → β) (hf : Function.Surjective f)
    (s : Equiv.Perm α) (hfs : ∀ x, f (s x) = f x)
    (horbit : ∀ x x', f x = f x' → ∃ n : ℕ, (s ^ n) x = x') :
    (difference (K := K) s).ker = (pull (K := K) f).range := by
  classical
  ext a
  constructor
  · intro ha
    have hstep (x : α) : a (s x) = a x := by
      have h := congrFun ha x
      change a (s x) - a x = 0 at h
      exact sub_eq_zero.mp h
    have hpow (n : ℕ) (x : α) : a ((s ^ n) x) = a x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    let t : β → α := fun y => Classical.choose (hf y)
    have ht (y : β) : f (t y) = y := Classical.choose_spec (hf y)
    refine ⟨fun y => a (t y), ?_⟩
    funext x
    obtain ⟨n, hn⟩ := horbit (t (f x)) x (ht (f x))
    change a (t (f x)) = a x
    exact (hpow n (t (f x))).symm.trans (congrArg a hn)
  · rintro ⟨b, rfl⟩
    apply funext
    intro x
    change b (f (s x)) - b (f x) = 0
    rw [hfs, sub_self]

/-- The sum of a fiberwise difference vanishes. -/
theorem range_difference_le_ker_push (f : α → β)
    (s : Equiv.Perm α) (hfs : ∀ x, f (s x) = f x) :
    (difference (K := K) s).range ≤ (push (K := K) f).ker := by
  classical
  rintro a ⟨b, rfl⟩
  apply funext
  intro y
  change (∑ x, if f x = y then b (s x) - b x else 0) = 0
  have heq : (∑ x, if f x = y then b (s x) else 0) =
      ∑ x, if f x = y then b x else 0 := by
    calc
      _ = ∑ x, if f (s x) = y then b (s x) else 0 := by simp_rw [hfs]
      _ = _ := Fintype.sum_equiv s _ _ (by intro x; rfl)
  have hd : (∑ x, if f x = y then b (s x) - b x else 0) =
      (∑ x, if f x = y then b (s x) else 0) -
        ∑ x, if f x = y then b x else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [hd]
  exact sub_eq_zero.mpr heq

/-- Fiber summation has exactly the generator differences as its kernel.
Rank-nullity avoids choosing cyclic indices or primitives. -/
theorem push_ker (f : α → β) (hf : Function.Surjective f)
    (s : Equiv.Perm α) (hfs : ∀ x, f (s x) = f x)
    (horbit : ∀ x x', f x = f x' → ∃ n : ℕ, (s ^ n) x = x') :
    (push (K := K) f).ker = (difference (K := K) s).range := by
  have hle := range_difference_le_ker_push (K := K) f s hfs
  have hd := LinearMap.finrank_range_add_finrank_ker (difference (K := K) s)
  have hn := LinearMap.finrank_range_add_finrank_ker (push (K := K) f)
  have hp := LinearMap.finrank_range_of_inj (pull_injective (K := K) f hf)
  have hntop : (push (K := K) f).range = ⊤ :=
    LinearMap.range_eq_top.mpr (push_surjective f hf)
  rw [difference_ker f hf s hfs horbit, hp] at hd
  rw [hntop, finrank_top] at hn
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

end NT0319R3FinitePermutation


namespace NT0319R3FixedPointCyclicExactness
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
open NT0319R2FixedPointMackey
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

noncomputable def fixedDeckPerm (P : Subgroup G) {X Y : BSet G}
    (f : X ⟶ Y) (s : ↥(deck G f)) : Equiv.Perm (FixedPoint P X) where
  toFun := fixedMap P (deckMor G f s)
  invFun := fixedMap P (deckMor G f s⁻¹)
  left_inv x := by
    apply Subtype.ext
    exact s.1.symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact s.1.apply_symm_apply x.1

theorem fixedDeckPerm_pow (P : Subgroup G) {X Y : BSet G}
    (f : X ⟶ Y) (s : ↥(deck G f)) (n : ℕ) (x : FixedPoint P X) :
    ((fixedDeckPerm P f s ^ n) x).1 = (s ^ n).1 x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change s.1 (((fixedDeckPerm P f s ^ n) x).1) = (s ^ (n+1)).1 x.1
    rw [ih, pow_succ']
    rfl

theorem fixedMap_surjective_cyclic (P : Subgroup G) [Group.IsPerfect P]
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (hc : IsCyclic ↥(deck G f)) : Function.Surjective (fixedMap P f) := by
  intro y
  obtain ⟨a₀⟩ := hf.1.1
  obtain ⟨g, hg⟩ := hf.2.1.2 (f.1 a₀) y.1
  let a := g • a₀
  have ha : f.1 a = y.1 := by rw [f.2]; exact hg
  refine ⟨⟨a, NT0319R3CyclicFixedPoints.perfect_fixed_lift f hf hc P y.1 y.2 a ha⟩, ?_⟩
  exact Subtype.ext ha

/-- Every cyclic Galois map gives the entire four-term exact sequence for
functions on points fixed by a perfect subgroup. -/
theorem cyclic_exactness (P : Subgroup G) [Group.IsPerfect P]
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (s : ↥(deck G f)) (hgen : ∀ e : ↥(deck G f), ∃ n : ℕ, e = s ^ n) :
    Function.Injective (pull P f) ∧
    (∀ a : FixedPoint P X → ZMod 2,
      pull P (deckMor G f s) a - a = 0 ↔ ∃ b, pull P f b = a) ∧
    (∀ a : FixedPoint P X → ZMod 2,
      push P f a = 0 ↔ ∃ a', pull P (deckMor G f s) a' - a' = a) ∧
    Function.Surjective (push P f) := by
  classical
  have hc : IsCyclic ↥(deck G f) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨s, by
      apply top_unique
      intro e _
      obtain ⟨n, rfl⟩ := hgen e
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers s) n⟩
  have hsurj := fixedMap_surjective_cyclic P f hf hc
  let t := fixedDeckPerm P f s
  have hft (x : FixedPoint P X) : fixedMap P f (t x) = fixedMap P f x := by
    apply Subtype.ext
    exact s.2.2 x.1
  have horbit (x x' : FixedPoint P X) (h : fixedMap P f x = fixedMap P f x') :
      ∃ n : ℕ, (t ^ n) x = x' := by
    obtain ⟨e, he, hex⟩ := hf.2.2 x.1 x'.1 (congrArg Subtype.val h)
    obtain ⟨n, hn⟩ := hgen ⟨e, he⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    rw [fixedDeckPerm_pow]
    have hval := congrArg (fun z : ↥(deck G f) => z.1 x.1) hn
    exact hval.symm.trans hex
  have hkerD := NT0319R3FinitePermutation.difference_ker
    (K := ZMod 2) (fixedMap P f) hsurj t hft horbit
  have hkerN := NT0319R3FinitePermutation.push_ker
    (K := ZMod 2) (fixedMap P f) hsurj t hft horbit
  refine ⟨pull_injective_of_fixedMap_surjective P f hsurj, ?_, ?_,
    push_surjective_of_fixedMap_surjective P f hsurj⟩
  · intro a
    change a ∈ (NT0319R3FinitePermutation.difference (K := ZMod 2) t).ker ↔
      a ∈ (NT0319R3FinitePermutation.pull (K := ZMod 2) (fixedMap P f)).range
    rw [hkerD]
  · intro a
    change a ∈ (NT0319R3FinitePermutation.push (K := ZMod 2) (fixedMap P f)).ker ↔
      a ∈ (NT0319R3FinitePermutation.difference (K := ZMod 2) t).range
    rw [hkerN]

end NT0319R3FixedPointCyclicExactness

namespace NT0319R3FixedPointDegreeLaw
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
open NT0319R2FixedPointMackey
open scoped BigOperators
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action on a Galois fiber over a fixed point. -/
@[reducible] def fiberAction (P : Subgroup G) {X Y : BSet G} (f : X ⟶ Y)
    (y : Y.carrier) (hy : ∀ p : P, (p : G) • y = y) :
    MulAction P {a : X.carrier // f.1 a = y} where
  smul p a := ⟨(p : G) • a.1, by rw [f.2, a.2, hy]⟩
  one_smul a := by apply Subtype.ext; exact one_smul G a.1
  mul_smul p q a := by apply Subtype.ext; exact mul_smul (p : G) (q : G) a.1

/-- A simple subgroup acts freely on a Galois fiber if that fiber has no
point fixed by the whole subgroup. Consequently its order divides the fiber
cardinality. -/
theorem card_subgroup_dvd_fiber (P : Subgroup G) [Finite P] [IsSimpleGroup P]
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (y : Y.carrier) (hy : ∀ p : P, (p : G) • y = y)
    (hno : ¬ ∃ a : X.carrier, f.1 a = y ∧ ∀ p : P, (p : G) • a = a) :
    Nat.card P ∣ Nat.card {a : X.carrier // f.1 a = y} := by
  classical
  let F := {a : X.carrier // f.1 a = y}
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype P := Fintype.ofFinite P
  letI : MulAction P F := fiberAction P f y hy
  let phi : P →* Equiv.Perm F := MulAction.toPermHom P F
  have hker_ne : phi.ker ≠ ⊤ := by
    intro hker
    obtain ⟨a₀⟩ := hf.1.1
    obtain ⟨g, hg⟩ := hf.2.1.2 (f.1 a₀) y
    let a : F := ⟨g • a₀, by rw [f.2]; exact hg⟩
    apply hno
    refine ⟨a.1, a.2, ?_⟩
    intro p
    have hp : p ∈ phi.ker := by rw [hker]; trivial
    exact congrArg Subtype.val (congrArg (fun e : Equiv.Perm F => e a)
      (MonoidHom.mem_ker.mp hp))
  have hker : phi.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal phi.ker phi.normal_ker).resolve_right hker_ne
  have hstab (a : F) : MulAction.stabilizer P a = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro p hp
    have hpa : (p : G) • a.1 = a.1 := congrArg Subtype.val hp
    have hpk : p ∈ phi.ker := by
      apply MonoidHom.mem_ker.mpr
      apply Equiv.ext
      intro b
      apply Subtype.ext
      obtain ⟨e, he, heb⟩ := hf.2.2 a.1 b.1 (a.2.trans b.2.symm)
      change (p : G) • b.1 = b.1
      calc
        (p : G) • b.1 = (p : G) • e a.1 := congrArg _ heb.symm
        _ = e ((p : G) • a.1) := (he.1 p a.1).symm
        _ = e a.1 := congrArg e hpa
        _ = b.1 := heb
    simpa only [hker] using hpk
  let Ω := Quotient (MulAction.orbitRel P F)
  letI : Fintype Ω := Fintype.ofFinite Ω
  letI (w : Ω) : Fintype (MulAction.orbit P w.out) := Fintype.ofFinite _
  letI (a : F) : Fintype (MulAction.stabilizer P a) := Fintype.ofFinite _
  have horbit (w : Ω) : Fintype.card (MulAction.orbit P w.out) = Fintype.card P := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P w.out
    simpa only [hstab, Fintype.card_ofSubsingleton, mul_one] using h
  have hcard : Fintype.card F = Fintype.card Ω * Fintype.card P := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits P F), Fintype.card_sigma]
    simp only [horbit, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
  exact dvd_mul_left _ _

/-- Connectedness makes all fiber cardinalities equal. -/
theorem fiber_card_eq {X Y : BSet G} (f : X ⟶ Y) (hY : IsConn G Y)
    (y z : Y.carrier) :
    Nat.card {a : X.carrier // f.1 a = y} = Nat.card {a : X.carrier // f.1 a = z} := by
  obtain ⟨g, hg⟩ := hY.2 y z
  apply Nat.card_congr
  exact
    { toFun := fun a => ⟨g • a.1, by rw [f.2, a.2, hg]⟩
      invFun := fun a => ⟨g⁻¹ • a.1, by rw [f.2, a.2, ← hg, inv_smul_smul]⟩
      left_inv := fun a => Subtype.ext (inv_smul_smul g a.1)
      right_inv := fun a => Subtype.ext (smul_inv_smul g a.1) }

/-- The fixed-point functor satisfies the degree-times-base norm condition
for every Galois map when the chosen simple subgroup has even order. -/
theorem degree_smul_mem_norm (P : Subgroup G) [Finite P] [IsSimpleGroup P]
    (hP : 2 ∣ Nat.card P) {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (y : Y.carrier) (b : FixedPoint P Y → ZMod 2) :
    (Nat.card {a : X.carrier // f.1 a = y}) • b ∈ (push P f).range := by
  classical
  by_cases hsurj : Function.Surjective (fixedMap P f)
  · exact push_surjective_of_fixedMap_surjective P f hsurj _
  · simp only [Function.Surjective, not_forall, not_exists] at hsurj
    obtain ⟨z, hz⟩ := hsurj
    have hno : ¬ ∃ a : X.carrier, f.1 a = z.1 ∧ ∀ p : P, (p : G) • a = a := by
      rintro ⟨a, ha, hfix⟩
      exact hz ⟨a, hfix⟩ (Subtype.ext ha)
    have hdiv := hP.trans (card_subgroup_dvd_fiber P f hf z.1 z.2 hno)
    rw [← fiber_card_eq f hf.2.1 y z.1] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hzero : (Nat.card {a : X.carrier // f.1 a = y}) • b = 0 := by
      funext z'
      change (Nat.card {a : X.carrier // f.1 a = y}) • b z' = 0
      rw [hk, mul_nsmul]
      rw [CharTwo.two_nsmul, smul_zero]
    rw [hzero]
    exact (push P f).range.zero_mem

end NT0319R3FixedPointDegreeLaw

/-! Unramified maps are Galois: the group-theoretic part alone.
The coset right-action and normal-stabilizer constructions are reused from
NT0318R2VerifiedPartial-20261021.lean, originally adapted there from
solutions/Neukirch_ANT_IV_6_Ex8.lean (NT-0321). Attribution preserved.
No profinite-integer classification theorem is needed for this part. -/


/-! Products of modulations and preservation of the cyclic norm index. -/
namespace NT0319R3ProductModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

noncomputable def product (A E : GModulation G) : GModulation G where
  obj X := AddCommGrpCat.of (A.obj X × E.obj X)
  pull f := (A.pull f).prodMap (E.pull f)
  push f := (A.push f).prodMap (E.push f)
  pull_id X := by ext p <;> simp [A.pull_id,E.pull_id]
  push_id X := by ext p <;> simp [A.push_id,E.push_id]
  pull_comp f g := by ext p <;> simp [A.pull_comp,E.pull_comp]
  push_comp f g := by ext p <;> simp [A.push_comp,E.push_comp]
  additive i j h := by
    have hA := A.additive i j h
    have hE := E.additive i j h
    constructor
    · intro a b hab
      apply Prod.ext
      · apply hA.1
        exact congrArg (fun z => (z.1.1,z.2.1)) hab
      · apply hE.1
        exact congrArg (fun z => (z.1.2,z.2.2)) hab
    · intro p
      obtain ⟨a,ha⟩ := hA.2 (p.1.1,p.2.1)
      obtain ⟨e,he⟩ := hE.2 (p.1.2,p.2.2)
      refine ⟨(a,e),?_⟩
      change ((A.pull i a,E.pull i e),(A.pull j a,E.pull j e)) = p
      have hai : A.pull i a = p.1.1 := congrArg Prod.fst ha
      have haj : A.pull j a = p.2.1 := congrArg Prod.snd ha
      have hei : E.pull i e = p.1.2 := congrArg Prod.fst he
      have hej : E.pull j e = p.2.2 := congrArg Prod.snd he
      exact Prod.ext
        (Prod.ext hai hei) (Prod.ext haj hej)
  mackey g' f' f g h := by
    have hA := A.mackey g' f' f g h
    have hE := E.mackey g' f' f g h
    apply AddMonoidHom.ext
    intro p
    exact Prod.ext (DFunLike.congr_fun hA p.1) (DFunLike.congr_fun hE p.2)

@[simp] theorem product_pull (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : (product A E).obj Y) :
    (product A E).pull f a = (A.pull f a.1,E.pull f a.2) := rfl

@[simp] theorem product_push (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (a : (product A E).obj X) :
    (product A E).push f a = (A.push f a.1,E.push f a.2) := rfl

theorem push_range_product (A E : GModulation G) {X Y : BSet G} (f : X ⟶ Y) :
    ((product A E).push f).range = (A.push f).range.prod (E.push f).range := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨e,he⟩⟩
    exact ⟨(a,e),Prod.ext ha he⟩

theorem cyclic_index_unchanged (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hE : Function.Surjective (E.push f)) :
    ((product A E).push f).range.index = (A.push f).range.index := by
  rw [push_range_product]
  calc
    _ = (A.push f).range.index * (E.push f).range.index :=
      AddSubgroup.index_prod (A.push f).range (E.push f).range
    _ = _ := by rw [AddMonoidHom.range_eq_top.mpr hE,AddSubgroup.index_top,mul_one]

theorem cyclic_kernel_exact_product (A E : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (e : ↥(deck G f))
    (hA : (A.push f).ker = ((A.pull (deckMor G f e)) - AddMonoidHom.id _).range)
    (hE : (E.push f).ker = ((E.pull (deckMor G f e)) - AddMonoidHom.id _).range) :
    ((product A E).push f).ker =
      (((product A E).pull (deckMor G f e)) - AddMonoidHom.id _).range := by
  ext p
  constructor
  · intro hp
    have hpa : p.1 ∈ (A.push f).ker := congrArg Prod.fst hp
    have hpe : p.2 ∈ (E.push f).ker := congrArg Prod.snd hp
    rw [hA] at hpa
    rw [hE] at hpe
    obtain ⟨a,ha⟩ := hpa
    obtain ⟨e,he⟩ := hpe
    exact ⟨(a,e),Prod.ext ha he⟩
  · rintro ⟨a,rfl⟩
    apply Prod.ext
    · have hh : A.pull (deckMor G f e) a.1 - a.1 ∈ (A.push f).ker := by
        rw [hA]; exact ⟨a.1,rfl⟩
      exact hh
    · have hh : E.pull (deckMor G f e) a.2 - a.2 ∈ (E.push f).ker := by
        rw [hE]; exact ⟨a.2,rfl⟩
      exact hh

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem hyp19_product (A E : GModulation G) (hA : IV_6_ex19.Hyp19 G A)
    (hE : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      ∀ e : ↥(deck G f), (∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n) →
        Function.Surjective (E.push f) ∧
        (E.push f).ker = ((E.pull (deckMor G f e)) - AddMonoidHom.id _).range) :
    IV_6_ex19.Hyp19 G (product A E) := by
  intro X Y f hf e he y
  have ha := hA X Y f hf e he y
  have he' := hE X Y f hf e he
  exact ⟨(cyclic_index_unchanged A E f he'.1).trans ha.1,
    cyclic_kernel_exact_product A E f e ha.2 he'.2⟩

noncomputable def valuation (A E Z : GModulation G) (v : GModulationHom G A Z) :
    GModulationHom G (product A E) Z where
  app X := (v.app X).comp (AddMonoidHom.fst _ _)
  natural_pull f := by
    apply AddMonoidHom.ext
    intro p
    exact DFunLike.congr_fun (v.natural_pull f) p.1
  natural_push f := by
    apply AddMonoidHom.ext
    intro p
    exact DFunLike.congr_fun (v.natural_push f) p.1

@[simp] theorem valuation_apply (A E Z : GModulation G) (v : GModulationHom G A Z)
    (X : BSet G) (a : (product A E).obj X) :
    (valuation A E Z v).app X a = v.app X a.1 := rfl

theorem henselian_product
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Z : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    (A E : GModulation G) (v : GModulationHom G A Z)
    (hv : IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A v) :
    IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ (product A E) (valuation A E Z v) := by
  obtain ⟨H,hint,hmod,hdiv,himage⟩ := hv
  refine ⟨H,hint,hmod,hdiv,?_⟩
  intro X hX
  rw [← himage X hX]
  congr 1
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.1,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(a,0),rfl⟩

end NT0319R3ProductModulation

namespace NT0319R3ProductModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem hyp18_product
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Z A E : GModulation G) (v : GModulationHom G A Z)
    (hA : IV_6_ex18.Hyp18 G d hd Z A v)
    (hE : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      ∀ e : ↥(deck G f), (∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n) →
        Function.Injective (E.pull f) ∧
        (∀ a : E.obj X, E.pull (deckMor G f e) a - a = 0 ↔
          ∃ b : E.obj Y, E.pull f b = a) ∧
        (E.push f).ker = ((E.pull (deckMor G f e)) - AddMonoidHom.id _).range ∧
        Function.Surjective (E.push f))
    (hdegree : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      ∀ (y : Y.carrier) (b : E.obj Y),
        (Nat.card {a : X.carrier // f.1 a = y}) • b ∈ (E.push f).range) :
    IV_6_ex18.Hyp18 G d hd Z (product A E) (valuation A E Z v) := by
  constructor
  · intro X Y hX hY f x hu e he
    have hf := NT0319R3UnramifiedGalois.unramified_isGalois G d hd hX hY f x hu
    have ha := hA.1 X Y hX hY f x hu e he
    have hs := hE X Y f hf e he
    refine ⟨?_,?_,?_,?_⟩
    · intro b hv hbzero
      apply Prod.ext
      · apply ha.1 b.1 hv
        exact congrArg Prod.fst hbzero
      · apply hs.1
        change E.pull f b.2 = E.pull f 0
        rw [map_zero]
        exact congrArg Prod.snd hbzero
    · intro a hva
      constructor
      · intro hfix
        have hfa : A.pull (deckMor G f e) a.1 - a.1 = 0 := congrArg Prod.fst hfix
        have hfe : E.pull (deckMor G f e) a.2 - a.2 = 0 := congrArg Prod.snd hfix
        obtain ⟨b,hvb,hb⟩ := (ha.2.1 a.1 hva).mp hfa
        obtain ⟨c,hc⟩ := (hs.2.1 a.2).mp hfe
        exact ⟨(b,c),hvb,Prod.ext hb hc⟩
      · rintro ⟨b,hvb,hba⟩
        apply Prod.ext
        · apply (ha.2.1 a.1 hva).mpr
          exact ⟨b.1,hvb,congrArg Prod.fst hba⟩
        · apply (hs.2.1 a.2).mpr
          exact ⟨b.2,congrArg Prod.snd hba⟩
    · intro a hva
      constructor
      · intro hnorm
        have hna : A.push f a.1 = 0 := congrArg Prod.fst hnorm
        have hne : a.2 ∈ (E.push f).ker := congrArg Prod.snd hnorm
        obtain ⟨b,hvb,hba⟩ := (ha.2.2.1 a.1 hva).mp hna
        rw [hs.2.2.1] at hne
        obtain ⟨c,hc⟩ := hne
        exact ⟨(b,c),hvb,Prod.ext hba hc⟩
      · rintro ⟨b,hvb,hba⟩
        apply Prod.ext
        · apply (ha.2.2.1 a.1 hva).mpr
          exact ⟨b.1,hvb,congrArg Prod.fst hba⟩
        · have hh : a.2 ∈ (E.push f).ker := by
            rw [hs.2.2.1]
            exact ⟨b.2,congrArg Prod.snd hba⟩
          exact hh
    · intro b hvb
      obtain ⟨a,hva,hab⟩ := ha.2.2.2 b.1 hvb
      obtain ⟨c,hc⟩ := hs.2.2.2 b.2
      exact ⟨(a,c),hva,Prod.ext hab hc⟩
  · intro X Y f hf y b
    obtain ⟨a,ha⟩ := hA.2 X Y f hf y b.1
    obtain ⟨c,hc⟩ := hdegree X Y f hf y b.2
    exact ⟨(a,c),Prod.ext ha hc⟩

end NT0319R3ProductModulation

namespace NT0319R3HypothesisPreservation
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R2FixedPointMackey NT0319R3ProductModulation
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable (R : Subgroup G) [Group.IsPerfect R] [Finite R] [IsSimpleGroup R]

/-- All the exactness data required by the product-preservation proof,
now specialized to the independently constructed fixed-point modulation. -/
theorem fixedPoint_exact_sequence {X Y : BSet G} (f : X ⟶ Y)
    (hf : IsGaloisMap G f) (e : ↥(deck G f))
    (he : ∀ ε : ↥(deck G f), ∃ n : ℕ, ε = e ^ n) :
    Function.Injective ((modulation G R).pull f) ∧
    (∀ a : (modulation G R).obj X,
      (modulation G R).pull (deckMor G f e) a - a = 0 ↔
        ∃ b, (modulation G R).pull f b = a) ∧
    ((modulation G R).push f).ker =
      (((modulation G R).pull (deckMor G f e)) - AddMonoidHom.id _).range ∧
    Function.Surjective ((modulation G R).push f) := by
  have hh := NT0319R3FixedPointCyclicExactness.cyclic_exactness R f hf e he
  refine ⟨hh.1, hh.2.1, ?_, hh.2.2.2⟩
  ext a
  exact hh.2.2.1 a

theorem augmentation_preserves_hypotheses
    (hcard : 2 ∣ Nat.card R)
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Z : GModulation G)
    (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    (A : GModulation G) (v : GModulationHom G A Z)
    (hv : IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Z A v)
    (h19 : IV_6_ex19.Hyp19 G A) :
    IV_6_ex17.IsHenselianVal G d hd Z ιZ hZ (product A (modulation G R))
      (valuation A (modulation G R) Z v) ∧
    IV_6_ex18.Hyp18 G d hd Z (product A (modulation G R))
      (valuation A (modulation G R) Z v) ∧
    IV_6_ex19.Hyp19 G (product A (modulation G R)) := by
  refine ⟨henselian_product d hd Z ιZ hZ A (modulation G R) v hv, ?_, ?_⟩
  · apply hyp18_product d hd hd_cont hd_surj Z A (modulation G R) v h18
    · intro X Y f hf e he
      exact fixedPoint_exact_sequence R f hf e he
    · intro X Y f hf y b
      exact NT0319R3FixedPointDegreeLaw.degree_smul_mem_norm R hcard f hf y b
  · apply hyp19_product A (modulation G R) h19
    intro X Y f hf e he
    have hh := fixedPoint_exact_sequence R f hf e he
    exact ⟨hh.2.2.2, hh.2.2.1⟩

end NT0319R3HypothesisPreservation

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


namespace NT0319R3CompletionTorsion
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A torsion class omitted by one actual Galois norm survives in every
universal-norm completion. This is an obstruction criterion, not an
instantiation of the original class-formation hypotheses. -/
theorem torsion_survives_completion
    (A Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl)
    (X : BSet G) (hX : IsConn G X)
    (c : NormCover G X) (b : A.obj X) (n : ℕ)
    (hb : n • b = 0) (hnorm : b ∉ (A.push c.map).range) :
    ∃ z : Ahat.obj X, z ≠ 0 ∧ n • z = 0 := by
  refine ⟨cmpl.app X b, ?_, by rw [← map_nsmul, hb, map_zero]⟩
  intro hzero
  have hker : b ∈ (cmpl.app X).ker := hzero
  rw [NT0319R2Completion.completionHom_ker G A Ahat cmpl hc X hX] at hker
  exact hnorm (AddSubgroup.mem_iInf.mp
    (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hker c.source) c.map) c.galois)

/-- Consequently a torsion-free component of P cannot be bijective to
such a completion component. -/
theorem no_injective_comparison_of_torsion
    (A P Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hc : IsUniversalNormCompletion G A Ahat cmpl)
    (X : BSet G) (hX : IsConn G X)
    (c : NormCover G X) (b : A.obj X) (n : ℕ)
    (hb : n • b = 0) (hnorm : b ∉ (A.push c.map).range)
    (htf : ∀ p : P.obj X, n • p = 0 → p = 0)
    (Psi : GModulationHom G Ahat P) :
    ¬ Function.Injective (Psi.app X) := by
  obtain ⟨z, hz, hzn⟩ := torsion_survives_completion A Ahat cmpl hc X hX c b n hb hnorm
  intro hinj
  apply hz
  apply hinj
  rw [map_zero]
  apply htf
  rw [← map_nsmul, hzn, map_zero]

end NT0319R3CompletionTorsion

/-! A new Ex20 diagnostic: the topological abelianization of a product
of a perfect group and an abelian group is the abelian factor. This does
not supply the valued modulation required by the benchmark. -/
namespace NT0319R3TopAbProduct
open LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u v
variable (H : Type u) [Group H] [Group.IsPerfect H]
  [TopologicalSpace H] [IsTopologicalGroup H]
variable (B : Type v) [CommGroup B] [TopologicalSpace B]
  [IsTopologicalGroup B] [T2Space B]

theorem commutator_product :
    commutator (H × B) = (MonoidHom.snd H B).ker := by
  have hprod : (⊤ : Subgroup (H × B)) = (⊤ : Subgroup H).prod (⊤ : Subgroup B) := by
    ext x
    simp
  rw [commutator_def, hprod, Subgroup.commutator_prod_prod]
  change (commutator H).prod (commutator B) = _
  have hcomm : commutator B = ⊥ := by
    rw [commutator_def]
    apply le_antisymm _ bot_le
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    simp [commutatorElement_def, mul_comm]
  rw [Group.IsPerfect.commutator_eq_top, hcomm]
  ext x
  simp

theorem closed_commutator_product :
    (commutator (H × B)).topologicalClosure = (MonoidHom.snd H B).ker := by
  rw [commutator_product]
  apply le_antisymm _ (Subgroup.le_topologicalClosure _)
  apply Subgroup.topologicalClosure_minimal _ le_rfl
  change IsClosed ((fun x : H × B => x.2) ⁻¹' {1})
  exact isClosed_singleton.preimage continuous_snd

noncomputable def topAbProductEquiv : TopologicalAbelianization (H × B) ≃* B :=
  (QuotientGroup.quotientMulEquivOfEq (closed_commutator_product H B)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd H B)
      (fun b => ⟨(1,b),rfl⟩))

/-- The abelian factor detects all finite torsion in this topological
abelianization. -/
theorem topAbProduct_torsion_free [IsMulTorsionFree B]
    (a : TopologicalAbelianization (H × B)) (n : ℕ) (hn : n ≠ 0)
    (ha : a ^ n = 1) : a = 1 := by
  apply (topAbProductEquiv H B).injective
  rw [map_one]
  apply (pow_eq_one_iff_left hn).mp
  rw [← map_pow, ha, map_one]

/-- In particular there is no nonzero element killed by two in the
additively written topological abelianization of H × Ẑ. -/
theorem zhatProduct_no_two_torsion
    (a : Additive (TopologicalAbelianization (H × Multiplicative ZHatModel)))
    (ha : (2 : ℕ) • a = 0) : a = 0 := by
  apply Additive.toMul.injective
  exact topAbProduct_torsion_free H (Multiplicative ZHatModel) a.toMul 2
    (by decide) ha

section Equivalence
variable {K L : Type*} [Group K] [Group L]
  [TopologicalSpace K] [TopologicalSpace L]
  [IsTopologicalGroup K] [IsTopologicalGroup L]

/-- A continuous group equivalence in both directions induces an
equivalence of the actual closed-commutator quotients. -/
noncomputable def topAbEquiv (e : K ≃* L)
    (he : Continuous e) (hei : Continuous e.symm) :
    TopologicalAbelianization K ≃* TopologicalAbelianization L where
  toFun := topAbelianizationMap e.toMonoidHom he
  invFun := topAbelianizationMap e.symm.toMonoidHom hei
  left_inv a := by
    induction a using QuotientGroup.induction_on with
    | _ k =>
      change QuotientGroup.mk (e.symm (e k)) = QuotientGroup.mk k
      rw [e.symm_apply_apply]
  right_inv a := by
    induction a using QuotientGroup.induction_on with
    | _ l =>
      change QuotientGroup.mk (e (e.symm l)) = QuotientGroup.mk l
      rw [e.apply_symm_apply]
  map_mul' := map_mul _
end Equivalence

end NT0319R3TopAbProduct


namespace NT0319R3PerfectCover
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R2FixedPointMackey
universe u
variable (H B : Type u) [Group H] [Group B] [Finite H]
  [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace B]

/-- The one-point transitive action. -/
@[reducible] def point : BSet (H × B) where
  carrier := PUnit
  act := { smul := fun _ x => x
           one_smul := fun _ => rfl
           mul_smul := fun _ _ _ => rfl }
  cont x := by
    change IsOpen {g : H × B | x = x}
    simpa only [Set.setOf_true] using (isOpen_univ : IsOpen (Set.univ : Set (H × B)))

/-- The regular H action pulled back along the first projection. -/
@[reducible] def regular : BSet (H × B) where
  carrier := H
  act := { smul := fun g x => g.1 * x
           one_smul := one_mul
           mul_smul := fun g h x => mul_assoc g.1 h.1 x }
  cont x := by
    change IsOpen {g : H × B | g.1 * x = x}
    have heq : {g : H × B | g.1 * x = x} = Prod.fst ⁻¹' ({1} : Set H) := by
      ext g
      simp
    rw [heq]
    exact (isOpen_discrete ({1} : Set H)).preimage continuous_fst

def cover : regular H B ⟶ point H B := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

theorem point_connected : IsConn (H × B) (point H B) := by
  refine ⟨⟨PUnit.unit⟩, fun a b => ⟨1, ?_⟩⟩
  exact Subsingleton.elim _ _

theorem regular_connected : IsConn (H × B) (regular H B) := by
  refine ⟨⟨1⟩, fun a b => ⟨(b*a⁻¹,1), ?_⟩⟩
  change b * a⁻¹ * a = b
  simp [mul_assoc]

theorem cover_galois : IsGaloisMap (H × B) (cover H B) := by
  refine ⟨regular_connected H B, point_connected H B, ?_⟩
  intro a b _
  let e : Equiv.Perm (regular H B).carrier := Equiv.mulRight (a⁻¹*b)
  refine ⟨e, ⟨?_,fun _ => rfl⟩,?_⟩
  · intro g x
    change g.1*x*(a⁻¹*b) = g.1*(x*(a⁻¹*b))
    exact mul_assoc _ _ _
  · change a*(a⁻¹*b)=b
    simp [mul_assoc]

def inertia : Subgroup (H × B) := (MonoidHom.snd H B).ker

theorem regular_no_fixed [Nontrivial H] :
    IsEmpty (FixedPoint (inertia H B) (regular H B)) := by
  refine ⟨?_⟩
  intro x
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have hx := x.2 (⟨(h,1),rfl⟩ : inertia H B)
  change h*x.1=x.1 at hx
  exact hh (mul_right_cancel (hx.trans (one_mul x.1).symm))

def point_fixed : FixedPoint (inertia H B) (point H B) :=
  ⟨PUnit.unit, fun _ => rfl⟩

noncomputable def oneClass : (modulation (H × B) (inertia H B)).obj (point H B) :=
  fun _ => 1

theorem oneClass_two : (2 : ℕ) • oneClass H B = 0 := by
  funext x
  change (2 : ℕ) • (1 : ZMod 2) = 0
  exact CharTwo.two_nsmul _

theorem oneClass_not_norm [Nontrivial H] :
    oneClass H B ∉ ((modulation (H × B) (inertia H B)).push (cover H B)).range := by
  classical
  letI := regular_no_fixed H B
  rintro ⟨a, ha⟩
  have he := congrFun ha (point_fixed H B)
  change (∑ x : FixedPoint (inertia H B) (regular H B),
    if fixedMap (inertia H B) (cover H B) x = point_fixed H B then a x else 0) = 1 at he
  simpa using he

end NT0319R3PerfectCover
namespace NT0319R3ConditionalObstruction
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R2FixedPointMackey NT0319R3PerfectCover NT0319R3ProductModulation
open NT0319R3TopAbProduct NT0319R3CompletionTorsion
variable (H : Type) [Group H] [Finite H] [Nontrivial H]
  [TopologicalSpace H] [DiscreteTopology H]
  [Group.IsPerfect H] [IsTopologicalGroup H]

noncomputable abbrev G := H × Multiplicative ZHatModel

noncomputable abbrev extra : GModulation (G H) :=
  modulation (G H) (inertia H (Multiplicative ZHatModel))

noncomputable abbrev augmented (A : GModulation (G H)) : GModulation (G H) :=
  product A (extra H)

/-- An actual element of order two excluded by an actual Galois norm,
independently of the chosen first summand. -/
theorem augmented_torsion_not_norm (A : GModulation (G H)) :
    ∃ (c : NormCover (G H) (point H (Multiplicative ZHatModel)))
      (b : (augmented H A).obj (point H (Multiplicative ZHatModel))),
      (2 : ℕ) • b = 0 ∧ b ∉ ((augmented H A).push c.map).range := by
  let c : NormCover (G H) (point H (Multiplicative ZHatModel)) :=
    ⟨regular H (Multiplicative ZHatModel), cover H (Multiplicative ZHatModel),
      cover_galois H (Multiplicative ZHatModel)⟩
  refine ⟨c, (0,oneClass H (Multiplicative ZHatModel)), ?_, ?_⟩
  · exact Prod.ext (nsmul_zero _) (oneClass_two H (Multiplicative ZHatModel))
  · rintro ⟨a, ha⟩
    apply oneClass_not_norm H (Multiplicative ZHatModel)
    exact ⟨a.2, congrArg Prod.snd ha⟩

def pointStabilizerEquiv (B : Type) [Group B] [TopologicalSpace B] :
    ↥(MulAction.stabilizer (H × B) (PUnit.unit : (point H B).carrier)) ≃* (H × B) where
  toFun := Subtype.val
  invFun g := ⟨g,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem piab_point_no_two_torsion (P : GModulation (G H))
    (ιP : ∀ X : BSet (G H), IsConn (G H) X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer (G H) x)))
    (p : P.obj (point H (Multiplicative ZHatModel)))
    (hp : (2 : ℕ) • p = 0) : p = 0 := by
  let B := Multiplicative ZHatModel
  let X := point H B
  let e := pointStabilizerEquiv H B
  let et := (topAbEquiv e continuous_subtype_val
    (Continuous.subtype_mk continuous_id _)).toAdditive
  let ep := ιP X (point_connected H B) PUnit.unit
  apply ep.injective
  apply et.injective
  rw [map_zero,map_zero]
  apply zhatProduct_no_two_torsion H
  rw [← map_nsmul, ← map_nsmul, hp, map_zero, map_zero]

/-- Conditional Ex20 obstruction for any completion of the augmented
modulation. The original valued base modulation remains to be supplied;
this theorem alone is not a counterexample to the benchmark. -/
theorem no_completion_comparison
    (A P Ahat : GModulation (G H))
    (ιP : ∀ X : BSet (G H), IsConn (G H) X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer (G H) x)))
    (cmpl : GModulationHom (G H) (augmented H A) Ahat)
    (hc : IsUniversalNormCompletion (G H) (augmented H A) Ahat cmpl) :
    ¬ ∃ Psi : GModulationHom (G H) Ahat P,
      ∀ X : BSet (G H), Function.Bijective (Psi.app X) := by
  obtain ⟨c,b,hb,hbn⟩ := augmented_torsion_not_norm H A
  rintro ⟨Psi,hPsi⟩
  exact no_injective_comparison_of_torsion (augmented H A) P Ahat cmpl hc
    (point H (Multiplicative ZHatModel)) (point_connected H (Multiplicative ZHatModel))
    c b 2 hb hbn (piab_point_no_two_torsion H P ιP) Psi
    (hPsi (point H (Multiplicative ZHatModel))).1

end NT0319R3ConditionalObstruction


namespace NT0319R3AugmentedFormation
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R3PerfectCover NT0319R3ConditionalObstruction NT0319R3ProductModulation

variable (H : Type) [Group H] [Finite H] [Nontrivial H]
  [TopologicalSpace H] [DiscreteTopology H]
  [Group.IsPerfect H] [IsTopologicalGroup H] [IsSimpleGroup H]

def inertiaEquiv (B : Type) [Group B] [TopologicalSpace B] : inertia H B ≃* H where
  toFun r := r.1.1
  invFun h := ⟨(h,1),rfl⟩
  left_inv r := by
    apply Subtype.ext
    exact Prod.ext rfl r.2.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

instance inertia_finite : Finite (inertia H (Multiplicative ZHatModel)) :=
  Finite.of_equiv H (inertiaEquiv H (Multiplicative ZHatModel)).symm.toEquiv

instance inertia_perfect : Group.IsPerfect (inertia H (Multiplicative ZHatModel)) :=
  Group.IsPerfect.ofSurjective
    (f := (inertiaEquiv H (Multiplicative ZHatModel)).symm.toMonoidHom)
    (inertiaEquiv H (Multiplicative ZHatModel)).symm.surjective

instance inertia_simple : IsSimpleGroup (inertia H (Multiplicative ZHatModel)) :=
  (inertiaEquiv H (Multiplicative ZHatModel)).isSimpleGroup

/-- The augmentation satisfies every henselian/cyclic-test premise in the
original Ex20 statement, as soon as a base satisfying those premises is
provided on H × Ẑ. -/
theorem augmented_hypotheses
    (hcard : 2 ∣ Nat.card H)
    (d : G H → ZHatModel) (hd : ∀ σ τ : G H, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Z : GModulation (G H))
    (ιZ : ∀ X : BSet (G H), IsConn (G H) X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod (G H) d hd Z ιZ)
    (A : GModulation (G H)) (v : GModulationHom (G H) A Z)
    (hv : IV_6_ex17.IsHenselianVal (G H) d hd Z ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 (G H) d hd Z A v)
    (h19 : IV_6_ex19.Hyp19 (G H) A) :
    IV_6_ex17.IsHenselianVal (G H) d hd Z ιZ hZ (augmented H A)
      (valuation A (extra H) Z v) ∧
    IV_6_ex18.Hyp18 (G H) d hd Z (augmented H A)
      (valuation A (extra H) Z v) ∧
    IV_6_ex19.Hyp19 (G H) (augmented H A) := by
  apply NT0319R3HypothesisPreservation.augmentation_preserves_hypotheses
    (inertia H (Multiplicative ZHatModel)) _ d hd hd_cont hd_surj Z ιZ hZ A v hv h18 h19
  rw [Nat.card_congr (inertiaEquiv H (Multiplicative ZHatModel)).toEquiv]
  exact hcard

/-- This is the exact Ex20 conclusion negated for the augmented modulation.
It is conditional on a completion and a pointed pi-ab modulation; it does
not assert the existence of a valued base satisfying the original premises. -/
theorem no_exact_conclusion
    (A P Ahat : GModulation (G H))
    (ιP : ∀ X : BSet (G H), IsConn (G H) X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer (G H) x)))
    (cmpl : GModulationHom (G H) (augmented H A) Ahat)
    (hc : IsUniversalNormCompletion (G H) (augmented H A) Ahat cmpl) :
    ¬ (∃ (Theta : GModulationHom (G H) (augmented H A) P)
      (Psi : GModulationHom (G H) Ahat P),
      (∀ X : BSet (G H), IsConn (G H) X →
        (Theta.app X).ker =
          ⨅ (Y : BSet (G H)) (f : Y ⟶ X) (_ : IsGaloisMap (G H) f),
            ((augmented H A).push f).range) ∧
      (∀ X : BSet (G H), Function.Bijective (Psi.app X)) ∧
      (∀ X : BSet (G H), (Psi.app X).comp (cmpl.app X) = Theta.app X)) := by
  rintro ⟨Theta,Psi,_,hPsi,_⟩
  exact no_completion_comparison H A P Ahat ιP cmpl hc ⟨Psi,hPsi⟩

end NT0319R3AugmentedFormation

/- The concrete alternating-group instance is reused with attribution from
NT0318R4FinitePerfectDiagnostic.lean. -/
namespace NT0319R3A5
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
open NT0319R3ConditionalObstruction NT0319R3AugmentedFormation
abbrev A5 := alternatingGroup (Fin 5)
instance : Group.IsPerfect A5 :=
  ⟨commutator_alternatingGroup_eq_top (α := Fin 5) (by decide)⟩
local instance : TopologicalSpace A5 := ⊥
local instance : DiscreteTopology A5 := ⟨rfl⟩

theorem even_card : 2 ∣ Nat.card A5 := by
  rw [nat_card_alternatingGroup]
  norm_num

def d (g : G A5) : ZHatModel := g.2.toAdd

theorem d_hom (g h : G A5) : d (g*h) = d g + d h := rfl

theorem d_continuous : Continuous d := continuous_snd

theorem d_surjective : Function.Surjective d :=
  fun z => ⟨(1,Multiplicative.ofAdd z),rfl⟩

example : IsTopologicalGroup (G A5) := inferInstance
example : CompactSpace (G A5) := inferInstance
example : TotallyDisconnectedSpace (G A5) := inferInstance
example : T2Space (G A5) := inferInstance

/-- With the group and degree fixed concretely, only the valued base
modulation remains to be constructed for the conditional obstruction. -/
theorem preserves_all_valued_hypotheses
    (Z : GModulation (G A5))
    (ιZ : ∀ X : BSet (G A5), IsConn (G A5) X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod (G A5) d d_hom Z ιZ)
    (A : GModulation (G A5)) (v : GModulationHom (G A5) A Z)
    (hv : IV_6_ex17.IsHenselianVal (G A5) d d_hom Z ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 (G A5) d d_hom Z A v)
    (h19 : IV_6_ex19.Hyp19 (G A5) A) :
    IV_6_ex17.IsHenselianVal (G A5) d d_hom Z ιZ hZ (augmented A5 A)
      (NT0319R3ProductModulation.valuation A (extra A5) Z v) ∧
    IV_6_ex18.Hyp18 (G A5) d d_hom Z (augmented A5 A)
      (NT0319R3ProductModulation.valuation A (extra A5) Z v) ∧
    IV_6_ex19.Hyp19 (G A5) (augmented A5 A) :=
  augmented_hypotheses A5 even_card d d_hom d_continuous d_surjective Z ιZ hZ A v hv h18 h19
end NT0319R3A5


namespace NT0319R3BaseExistenceReduction
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R3ConditionalObstruction NT0319R3AugmentedFormation NT0319R3ProductModulation
variable (H : Type) [Group H] [Finite H] [Nontrivial H]
  [TopologicalSpace H] [DiscreteTopology H]
  [Group.IsPerfect H] [IsTopologicalGroup H] [IsSimpleGroup H]

/-- Given a valued base on H × Ẑ, construct ALL the original Ex20 premises
for an augmentation and prove its exact conclusion false. The supplied base
premises remain unconstructed; thus this is a conditional counterexample. -/
theorem conditional_counterexample
    (hcard : 2 ∣ Nat.card H)
    (d : G H → ZHatModel) (hd : ∀ σ τ : G H, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Z : GModulation (G H))
    (ιZ : ∀ X : BSet (G H), IsConn (G H) X → Z.obj X ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod (G H) d hd Z ιZ)
    (A : GModulation (G H)) (v : GModulationHom (G H) A Z)
    (hv : IV_6_ex17.IsHenselianVal (G H) d hd Z ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 (G H) d hd Z A v)
    (h19 : IV_6_ex19.Hyp19 (G H) A) :
    ∃ (B : GModulation (G H)) (w : GModulationHom (G H) B Z),
      IV_6_ex17.IsHenselianVal (G H) d hd Z ιZ hZ B w ∧
      IV_6_ex18.Hyp18 (G H) d hd Z B w ∧
      IV_6_ex19.Hyp19 (G H) B ∧
      ∃ (P : GModulation (G H))
        (ιP : ∀ X : BSet (G H), IsConn (G H) X → ∀ x : X.carrier,
          P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer (G H) x))),
        IsPiAbModulation (G H) P ιP ∧
        ∃ (Ahat : GModulation (G H)) (cmpl : GModulationHom (G H) B Ahat),
          IsUniversalNormCompletion (G H) B Ahat cmpl ∧
          ¬ (∃ (Theta : GModulationHom (G H) B P) (Psi : GModulationHom (G H) Ahat P),
            (∀ X : BSet (G H), IsConn (G H) X →
              (Theta.app X).ker =
                ⨅ (Y : BSet (G H)) (f : Y ⟶ X) (_ : IsGaloisMap (G H) f), (B.push f).range) ∧
            (∀ X : BSet (G H), Function.Bijective (Psi.app X)) ∧
            (∀ X : BSet (G H), (Psi.app X).comp (cmpl.app X) = Theta.app X)) := by
  let B := augmented H A
  let w := valuation A (extra H) Z v
  have hB := augmented_hypotheses H hcard d hd hd_cont hd_surj Z ιZ hZ A v hv h18 h19
  obtain ⟨Ahat,cmpl,hc⟩ := Neukirch_ANT_IV_6_Ex14.Sec6B.IV_6_ex14.statement (G := G H) B
  refine ⟨B,w,hB.1,hB.2.1,hB.2.2,piAbModulation (G H),
    (fun X hX x => connectedPointEvaluation (G H) X hX x),
    piAbModulation_isPiAb (G H),Ahat,cmpl,hc,?_⟩
  exact no_exact_conclusion H A (piAbModulation (G H)) Ahat
    (fun X hX x => connectedPointEvaluation (G H) X hX x) cmpl hc

end NT0319R3BaseExistenceReduction

end NT0319CounterexampleAugmentation

/- Inlined from solutions/Neukirch_ANT_IV_6_Ex15.lean; its NT-0301 arithmetic attribution is retained. -/
section NT0319CounterexampleZMod
/- @problem
id:          NT-0314
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex15.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/324
upstream:
reviewed_by:
defects:
-/

/- NT-0301 proof-only arithmetic through the end of its namespace is copied
   from .workspace/tmp/nt0301-prop/NT0301ProPNormalizedDegreeClassification.lean.
   The NT-0314 bridge follows that existing proof. -/

/-!
# Parameterized degree data for NT-0301

This is the first codomain-independent layer of the abstract reciprocity
development.  The existing `ClassFormation.DegreeData` fixes its codomain to
`Multiplicative ZHat`; here the additive degree target is a parameter.

The finite Frobenius lifting step uses the fact that every class modulo a
finite-index subgroup has a strictly positive integral representative. This
file proves that fact for `ZP P` using a finite Chinese remainder argument
and openness of full-rank multiple subgroups.
-/

set_option autoImplicit false

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable section

universe u v

/-- A chosen copy of the integers in an additive degree target. -/
structure IntegralDegreeTarget (C : Type v) [AddCommGroup C] where
  integer : ℤ →+ C

namespace IntegralDegreeTarget

variable {C : Type v} [AddCommGroup C]

/-- The multiplicative degree corresponding to the integer `n`. -/
def positive (T : IntegralDegreeTarget C) (n : ℕ) : Multiplicative C :=
  Multiplicative.ofAdd (T.integer (n : ℤ))

@[simp] theorem positive_zero (T : IntegralDegreeTarget C) : T.positive 0 = 1 := by
  simp [positive]

@[simp] theorem positive_add (T : IntegralDegreeTarget C) (m n : ℕ) :
    T.positive (m + n) = T.positive m * T.positive n := by
  simp [positive, Nat.cast_add]

end IntegralDegreeTarget

/-- The finite-index coset property of the degree target used to produce
strictly positive Frobenius lifts. -/
def PositiveCosetRepresentatives {C : Type v} [AddCommGroup C]
    (T : IntegralDegreeTarget C) : Prop :=
  ∀ J : Subgroup (Multiplicative C), J.index ≠ 0 → ∀ z : Multiplicative C,
    ∃ n : ℕ, 0 < n ∧ z⁻¹ * T.positive n ∈ J

/-- Every prime divisor of an index belongs to `P`. -/
def HasPrimeSupport (P : Set Nat.Primes) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {C : Type v} [AddCommGroup C] [TopologicalSpace C]

/-- Degree data with a parameterized profinite additive target.  This is the
codomain-general counterpart of `ClassFormation.DegreeData`. -/
structure DegreeData (G : Type u) [Group G] [TopologicalSpace G]
    (C : Type v) [AddCommGroup C] [TopologicalSpace C] where
  target : IntegralDegreeTarget C
  degree : G →ₜ* Multiplicative C
  degree_surjective : Function.Surjective degree

namespace DegreeData

variable (D : DegreeData G C)

/-- The inertia subgroup of a parameterized degree map. -/
def inertia : Subgroup G := D.degree.toMonoidHom.ker

@[simp] theorem mem_inertia_iff (g : G) : g ∈ D.inertia ↔ D.degree g = 1 :=
  Iff.rfl

/-- The image of a subgroup under the actual degree map. -/
def subgroupImage (H : Subgroup G) : Subgroup (Multiplicative C) :=
  H.map D.degree.toMonoidHom

/-- The actual residue degree attached to a subgroup. -/
def residueDegree (H : Subgroup G) : ℕ := (D.subgroupImage H).index

/-- The degree image of the full ambient group is the whole target. -/
@[simp] theorem subgroupImage_top : D.subgroupImage ⊤ = ⊤ := by
  exact Subgroup.map_top_of_surjective D.degree.toMonoidHom D.degree_surjective

@[simp] theorem residueDegree_top : D.residueDegree ⊤ = 1 := by
  simp [residueDegree]

/-- A finite-index subgroup has finite-index degree image.  This is the
group-theoretic input which lets the target's positive-coset property apply. -/
theorem subgroupImage_index_ne_zero (H : Subgroup G) (hH : H.index ≠ 0) :
    (D.subgroupImage H).index ≠ 0 := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  have hcomap : ((D.subgroupImage H).comap D.degree.toMonoidHom).index =
      (D.subgroupImage H).index :=
    Subgroup.index_comap_of_surjective _ D.degree_surjective
  rw [hcomap] at hdvd
  intro hz
  rw [hz] at hdvd
  exact hH (zero_dvd_iff.mp hdvd)

/-- The index of the degree image divides the original subgroup index. -/
theorem subgroupImage_index_dvd (H : Subgroup G) :
    (D.subgroupImage H).index ∣ H.index := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  rwa [Subgroup.index_comap_of_surjective _ D.degree_surjective] at hdvd

/-- A representative of a finite quotient whose degree is a strictly positive
integral degree.  This is the parameterized version of the core lifting
calculation in `frobeniusRestriction_surjective`.

It is deliberately stated directly on quotient representatives, so it does
not depend on the later normalized-degree, abstract-field, or valuation APIs. -/
theorem exists_positive_degree_quotientRepresentative
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n := by
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    hpositive (D.subgroupImage N) hImage0 (D.degree s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show D.degree l = _ from hdl]
    simp

/-- Surjectivity formulation of the positive Frobenius lifting theorem. -/
theorem positiveFrobeniusRestriction_surjective
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] :
    Function.Surjective
      (fun x : {t : G // ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n} =>
        (QuotientGroup.mk x.1 : G ⧸ N)) := by
  intro q
  obtain ⟨t, htq, n, hn, hdt⟩ :=
    D.exists_positive_degree_quotientRepresentative hpositive N q
  exact ⟨⟨t, n, hn, hdt⟩, htq⟩

end DegreeData

/-! The actual `ZP P` target and its elementary integral-degree formulas. -/

open LeanNTBench.ClassField

/-- The diagonal integer map into the product of the selected `p`-adic
integer rings. -/
def zpIntegralTarget (P : Set Nat.Primes) : IntegralDegreeTarget (ZP P) where
  integer :=
    { toFun := fun m p => (m : ℤ_[(p : Nat.Primes).1])
      map_zero' := by ext p; simp
      map_add' := by intro m n; ext p; simp }

@[simp] theorem zpIntegralTarget_integer_apply (P : Set Nat.Primes) (m : ℤ)
    (p : P) : (zpIntegralTarget P).integer m p = (m : ℤ_[(p : Nat.Primes).1]) :=
  rfl

@[simp] theorem zp_positive_apply (P : Set Nat.Primes) (n : ℕ) (p : P) :
    ((zpIntegralTarget P).positive n).toAdd p = (n : ℤ_[(p : Nat.Primes).1]) :=
  rfl

/-- The positive degrees used in NT-0301 are powers of the diagonal degree
one, just as in the all-prime `ZHat` development. -/
theorem zp_positive_eq_pow_one (P : Set Nat.Primes) (n : ℕ) :
    (zpIntegralTarget P).positive n =
      (Multiplicative.ofAdd ((1 : ℕ) : ZP P)) ^ n := by
  apply Multiplicative.ext
  ext p
  simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-- The original degree homomorphism packages directly as parameterized
degree data; no equivalence with `ZHat` is used. -/
def zpDegreeData (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    DegreeData G (ZP P) where
  target := zpIntegralTarget P
  degree :=
    { toMonoidHom := d
      continuous_toFun := hd_cont }
  degree_surjective := hd_surj

@[simp] theorem zpDegreeData_degree (P : Set Nat.Primes)
    (d : G →* Multiplicative (ZP P)) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d) (g : G) :
    (zpDegreeData P d hd_cont hd_surj).degree g = d g :=
  rfl

/-- The parameterized residue degree agrees definitionally with the
benchmark's actual residue degree on open subgroups. -/
@[simp] theorem zpDegreeData_residueDegree_open
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (H : OpenSubgroup G) :
    (zpDegreeData P d hd_cont hd_surj).residueDegree H.toSubgroup =
      residueDegree d H :=
  rfl

/-- The parameterized inertia subgroup is the actual kernel of `d`. -/
@[simp] theorem zpDegreeData_inertia
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    (zpDegreeData P d hd_cont hd_surj).inertia = d.ker :=
  rfl

/-- The base valuation input is converted to the unique normalized family
already constructed in `Common.ClassField.BasePValuation`. -/
def zpValuationData
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d) :
    PValuation (G := G) (A := A) P d :=
  v.toPValuation hd_surj

@[simp] theorem zpValuationData_at_top
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d)
    (a : Fixed (G := G) (A := A) (⊤ : OpenSubgroup G)) :
    (zpValuationData P d hd_surj v).valuation ⊤ a = v.valuation a := by
  exact v.normalizedHom_top hd_surj a

/-! Adapted from the open-multiples argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex). -/

theorem zp_nsmul_range_isOpen (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP P => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP P => n • z) := by
    intro x hx
    let z : ZP P := fun p =>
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
  have hzero : (0 : ZP P) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP P) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

/-! Adapted from the finite CRT and diagonal-density argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex).  The index type is now arbitrary `P`. -/

theorem zp_finite_approximation (P : Set Nat.Primes) (s : Finset {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
    (k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ)
    (x : ZP P) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p _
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
    (P : Set Nat.Primes) (p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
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
theorem zp_nat_diagonal_dense (P : Set Nat.Primes) :
    DenseRange (fun n : ℕ => (n : ZP P)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open P p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation P s k x
  refine ⟨(a : ZP P), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open P p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open P p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

/-- Every finite-index subgroup of the selected p-adic product is open.
The exponent `J.index` places an open full-rank multiple subgroup inside it. -/
theorem zp_finiteIndexSubgroup_isOpen (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) (hJ : J.index ≠ 0) :
    IsOpen (J : Set (Multiplicative (ZP P))) := by
  letI : J.Normal := inferInstance
  have hsubset : Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z)) ⊆ (J : Set (Multiplicative (ZP P))) := by
    rintro x ⟨z, rfl⟩
    change (Multiplicative.ofAdd z) ^ J.index ∈ J
    exact J.pow_index_mem _
  have hopen : IsOpen (Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z))) := by
    have h := zp_nsmul_range_isOpen P J.index hJ
    convert (isOpenMap_ofAdd _ h) using 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨J.index • z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hone : (1 : Multiplicative (ZP P)) ∈
      Set.range (fun z : ZP P => Multiplicative.ofAdd (J.index • z)) := by
    exact ⟨0, by simp⟩
  exact J.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hopen.mem_nhds hone) hsubset)

/-- The arithmetic coset property needed from `ZP P`, restricted to the
indices which can arise from finite pro-`P` quotients. -/
def ProPPositiveCosetRepresentatives (P : Set Nat.Primes) : Prop :=
  ∀ J : Subgroup (Multiplicative (ZP P)),
    J.index ≠ 0 → HasPrimeSupport P J.index →
    ∀ z : Multiplicative (ZP P),
      ∃ n : ℕ, 0 < n ∧ z⁻¹ * (zpIntegralTarget P).positive n ∈ J

/-- Every finite-index degree coset contains a positive integral
representative.  The proof uses openness and the CRT density of diagonal
naturals; the prime-support restriction is consequently unnecessary here. -/
theorem zp_proPPositiveCosetRepresentatives (P : Set Nat.Primes) :
    ProPPositiveCosetRepresentatives P := by
  intro J hJ _ z
  have hOpenJ : IsOpen (J : Set (Multiplicative (ZP P))) :=
    zp_finiteIndexSubgroup_isOpen P J hJ
  have hOpenCoset : IsOpen {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J} :=
    hOpenJ.preimage (continuous_const.mul continuous_id)
  have hNonempty : {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J}.Nonempty := by
    exact ⟨z, by simp⟩
  have hDense : DenseRange (fun n : ℕ => (zpIntegralTarget P).positive n) := by
    have h := zp_nat_diagonal_dense P
    have hOfAdd : DenseRange (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) :=
      (show Function.Surjective (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) from
        fun x => ⟨x.toAdd, rfl⟩).denseRange
    have hComp := hOfAdd.comp h continuous_ofAdd
    exact hComp
  obtain ⟨x, hx, n, hn⟩ :=
    (dense_iff_inter_open.mp hDense) _ hOpenCoset hNonempty
  by_cases hn0 : n = 0
  · refine ⟨J.index, Nat.pos_of_ne_zero hJ, ?_⟩
    have hx0 : z⁻¹ ∈ J := by
      rcases hn with rfl
      simpa [hn0, IntegralDegreeTarget.positive] using hx
    have hpow : (zpIntegralTarget P).positive J.index ∈ J := by
      letI : J.Normal := inferInstance
      rw [zp_positive_eq_pow_one]
      exact J.pow_index_mem _
    exact J.mul_mem hx0 hpow
  · refine ⟨n, Nat.pos_of_ne_zero hn0, ?_⟩
    simpa [← hn] using hx

/-- The pro-`P` restriction passes to a subgroup's degree image. -/
theorem degreeImage_hasPrimeSupport
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) (hproP : HasPrimeSupport P N.index) :
    HasPrimeSupport P ((zpDegreeData P d hd_cont hd_surj).subgroupImage N).index := by
  intro q hq hqImage
  apply hproP q hq
  exact dvd_trans hqImage
    ((zpDegreeData P d hd_cont hd_surj).subgroupImage_index_dvd N)

/-- Positive Frobenius representatives in a finite pro-`P` quotient. The
arithmetic coset theorem is proved above for arbitrary `P`. -/
theorem exists_proP_positive_degree_quotientRepresentative
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (hproP : HasPrimeSupport P N.index) (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ d t = Multiplicative.ofAdd ((n : ℕ) : ZP P) := by
  let D := zpDegreeData P d hd_cont hd_surj
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  have hsupport : HasPrimeSupport P (D.subgroupImage N).index :=
    degreeImage_hasPrimeSupport P d hd_cont hd_surj N hproP
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    (zp_proPPositiveCosetRepresentatives P)
      (D.subgroupImage N) hImage0 hsupport (d s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show d l = _ from hdl]
    apply Multiplicative.ext
    ext p
    simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-! Finite-index classification for an arbitrary selected set of primes. -/

/-- Every coset of a finite-index subgroup contains a diagonal natural integer. -/
theorem zp_coset_contains_nat (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) (x : ZP P) :
    ∃ a : ℕ, x - (a : ZP P) ∈ J := by
  have hOpen : IsOpen (J : Set (ZP P)) := by
    have h := zp_finiteIndexSubgroup_isOpen P J.toSubgroup hJ
    exact h
  have hCoset : IsOpen {y : ZP P | x - y ∈ J} :=
    hOpen.preimage (continuous_const.sub continuous_id)
  have hNonempty : {y : ZP P | x - y ∈ J}.Nonempty :=
    ⟨x, by simp⟩
  obtain ⟨_, hy, a, rfl⟩ :=
    (dense_iff_inter_open.mp (zp_nat_diagonal_dense P)) _ hCoset hNonempty
  exact ⟨a, hy⟩

/-- A finite-index additive subgroup of `ZP P` is the image of
multiplication by its index. -/
theorem zp_addSubgroup_eq_nsmul_range (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZP P) J.index).range := by
  have hle : (nsmulAddMonoidHom (α := ZP P) J.index).range ≤ J := by
    rintro y ⟨x, rfl⟩
    exact J.nsmul_index_mem x
  have hRangeOpen : IsOpen
      ((nsmulAddMonoidHom (α := ZP P) J.index).range : Set (ZP P)) := by
    simpa [AddMonoidHom.coe_range] using zp_nsmul_range_isOpen P J.index hJ
  have hDense : DenseRange (fun a : ℕ => (a : ZP P)) := zp_nat_diagonal_dense P
  have hInt : ∀ a : ℕ, (a : ZP P) ∈ J →
      (a : ZP P) ∈ (nsmulAddMonoidHom (α := ZP P) J.index).range := by
    intro a ha
    have hdiv : J.index ∣ a := by
      letI : J.Normal := inferInstance
      let q : (ZP P) ⧸ J := ((1 : ℕ) : ZP P)
      have hgen : ∀ y : (ZP P) ⧸ J, y ∈ AddSubgroup.zmultiples q := by
        refine Quotient.ind' (fun x => ?_)
        obtain ⟨b, hb⟩ := zp_coset_contains_nat P J hJ x
        have heq : (x : (ZP P) ⧸ J) = (b : ℕ) • q := by
          apply (QuotientAddGroup.eq_iff_sub_mem).2
          simpa [q, Nat.smul_one_eq_cast] using hb
        change (x : (ZP P) ⧸ J) ∈ AddSubgroup.zmultiples q
        rw [heq]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples q) _
      have horder : addOrderOf q = J.index := by
        rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen]
        exact (AddSubgroup.index_eq_card J).symm
      have hz : a • q = 0 := by
        have hq : ((a : ZP P) : (ZP P) ⧸ J) = 0 :=
          (QuotientAddGroup.eq_zero_iff (a : ZP P)).mpr ha
        calc
          a • q = ((a • (1 : ZP P) : ZP P) : (ZP P) ⧸ J) := by
            change a • ((1 : ZP P) : (ZP P) ⧸ J) = _
            exact (map_nsmul (QuotientAddGroup.mk' J) a (1 : ZP P)).symm
          _ = ((a : ZP P) : (ZP P) ⧸ J) := by
            congr 1
            ext p
            simp
          _ = 0 := hq
      exact horder ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    obtain ⟨b, rfl⟩ := hdiv
    exact ⟨(b : ZP P), by ext p; simp [nsmul_eq_mul, Nat.cast_mul]⟩
  apply le_antisymm
  · intro x hx
    have hCoset : IsOpen {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range} :=
      hRangeOpen.preimage (continuous_const.sub continuous_id)
    have hNonempty : {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range}.Nonempty :=
      ⟨x, by
        change x - x ∈
          (nsmulAddMonoidHom (α := ZP P) J.index).range
        rw [sub_self]
        exact AddSubgroup.zero_mem _⟩
    obtain ⟨_, hy, a, rfl⟩ :=
      (dense_iff_inter_open.mp hDense) _ hCoset hNonempty
    have haJ : (a : ZP P) ∈ J := by
      convert J.sub_mem hx (hle hy) using 1
      ext p
      simp
    have haR := hInt a haJ
    have hsum := (nsmulAddMonoidHom (α := ZP P) J.index).range.add_mem hy haR
    simpa using hsum
  · exact hle

/-- Multiplication by a positive integer on the selected p-adic product. -/
def zpMulNat (P : Set Nat.Primes) (n : ℕ) :
    ContinuousAddMonoidHom (ZP P) (ZP P) where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

@[simp] theorem zpMulNat_apply (P : Set Nat.Primes) (n : ℕ) (x : ZP P) :
    zpMulNat P n x = n • x := rfl

theorem zpMulNat_injective (P : Set Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (zpMulNat P n) := by
  intro x y h
  apply zp_pow_injective (P := P) hn
  exact congrArg Multiplicative.ofAdd h

/-- Continuous division by a positive integer on its image. -/
noncomputable def zpDivide (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    ContinuousAddMonoidHom (zpMulNat P n).toAddMonoidHom.range (ZP P) := by
  let e : ZP P ≃+
      (zpMulNat P n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zpMulNat_injective P hn)
  have he : Continuous e := by
    change Continuous fun x : ZP P =>
      (⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :
        (zpMulNat P n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zpMulNat P n))
      fun x => ⟨x, rfl⟩
  let h : ZP P ≃ₜ
      (zpMulNat P n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e.symm.toAddMonoidHom with
      continuous_toFun := h.symm.continuous }

@[simp] theorem zpMulNat_zpDivide (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (y : (zpMulNat P n).toAddMonoidHom.range) :
    zpMulNat P n (zpDivide P n hn y) = y.1 := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :=
    Subtype.ext hx.symm
  rw [hy]
  change zpMulNat P n
    ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x)) = _
  rw [AddEquiv.symm_apply_apply]

@[simp] theorem zpDivide_zpMulNat (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (x : ZP P) :
    zpDivide P n hn ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ = x := by
  change
    (AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x) = x
  exact AddEquiv.symm_apply_apply _ _

namespace DegreeData

variable {P : Set Nat.Primes}
variable (D : DegreeData G (ZP P)) [IsTopologicalGroup G]
  [CompactSpace G]

/-- Additive image of the degree of an open subgroup. -/
def subgroupImageAdd (H : OpenSubgroup G) : AddSubgroup (ZP P) :=
  Subgroup.toAddSubgroup' (D.subgroupImage H.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem subgroupImageAdd_index (H : OpenSubgroup G) :
    (D.subgroupImageAdd H).index = D.residueDegree H.toSubgroup := by
  exact Subgroup.index_toAddSubgroup

theorem residueDegree_open_ne_zero (H : OpenSubgroup G) :
    D.residueDegree H.toSubgroup ≠ 0 := by
  have hFinite : Finite (G ⧸ H.toSubgroup) :=
    H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  exact D.subgroupImage_index_ne_zero H.toSubgroup
    H.toSubgroup.index_ne_zero_of_finite

/-- Classification of the actual open subgroup degree image. -/
theorem subgroupImageAdd_eq_mulNat_range (H : OpenSubgroup G) :
    D.subgroupImageAdd H =
      (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  convert zp_addSubgroup_eq_nsmul_range P
    (D.subgroupImageAdd H)
    (by simpa using D.residueDegree_open_ne_zero H)

/-- The original degree restricted to H, with membership in its indexed
multiple subgroup certified by the image classification. -/
def restrictedDegreeInMulNatRange (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  refine ⟨(D.degree k.1).toAdd, ?_⟩
  rw [← D.subgroupImageAdd_eq_mulNat_range H]
  change D.degree k.1 ∈ D.subgroupImage H.toSubgroup
  exact ⟨k.1, k.2, rfl⟩

/-- The normalized degree d_H = d / f_H for every open subgroup. -/
def normalizedDegree (H : OpenSubgroup G) :
    H.toSubgroup →ₜ* Multiplicative (ZP P) where
  toFun k := Multiplicative.ofAdd
    (zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H k))
  map_one' := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H 1) = 0
    rw [show D.restrictedDegreeInMulNatRange H 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd (map_one D.degree)]
    exact map_zero _
  map_mul' x y := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
        (D.residueDegree_open_ne_zero H)
        (D.restrictedDegreeInMulNatRange H (x * y)) =
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H x) +
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H y)
    rw [show D.restrictedDegreeInMulNatRange H (x * y) =
        D.restrictedDegreeInMulNatRange H x +
          D.restrictedDegreeInMulNatRange H y by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul D.degree x.1 y.1)]
    exact map_add _ _ _
  continuous_toFun := by
    apply (continuous_ofAdd.comp
      (map_continuous
        (zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)))).comp
    exact Continuous.subtype_mk
      (continuous_toAdd.comp
        (D.degree.continuous_toFun.comp continuous_subtype_val))
      (fun k => (D.restrictedDegreeInMulNatRange H k).2)

theorem residueDegree_nsmul_normalizedDegree (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    D.residueDegree H.toSubgroup • (D.normalizedDegree H k).toAdd =
      (D.degree k.1).toAdd := by
  exact zpMulNat_zpDivide P (D.residueDegree H.toSubgroup)
    (D.residueDegree_open_ne_zero H)
    (D.restrictedDegreeInMulNatRange H k)

/-- The normalized degree onto the selected p-adic product. -/
theorem normalizedDegree_surjective (H : OpenSubgroup G) :
    Function.Surjective (D.normalizedDegree H) := by
  intro z
  have hzImageAdd : D.residueDegree H.toSubgroup • z.toAdd ∈
      D.subgroupImageAdd H := by
    rw [D.subgroupImageAdd_eq_mulNat_range H]
    exact ⟨z.toAdd, rfl⟩
  have hzImage : Multiplicative.ofAdd
      (D.residueDegree H.toSubgroup • z.toAdd) ∈
      D.subgroupImage H.toSubgroup := hzImageAdd
  obtain ⟨k, hk⟩ := hzImage
  obtain ⟨hkH, hkD⟩ := hk
  refine ⟨⟨k, hkH⟩, ?_⟩
  apply Multiplicative.ext
  apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
  change D.residueDegree H.toSubgroup •
    (D.normalizedDegree H ⟨k, hkH⟩).toAdd =
      D.residueDegree H.toSubgroup • z.toAdd
  rw [D.residueDegree_nsmul_normalizedDegree H]
  exact congrArg Multiplicative.toAdd hkD

/-- Kernel of normalized degree equals the inertia inside the open subgroup. -/
theorem normalizedDegree_ker (H : OpenSubgroup G) :
    (D.normalizedDegree H).toMonoidHom.ker =
      (D.inertia).subgroupOf H.toSubgroup := by
  ext k
  constructor
  · intro hk
    change D.degree k.1 = 1
    apply Multiplicative.ext
    rw [← D.residueDegree_nsmul_normalizedDegree H k]
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd = 0
    rw [show D.normalizedDegree H k = 1 from hk]
    simp
  · intro hk
    apply Multiplicative.ext
    apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd =
        D.residueDegree H.toSubgroup • (1 : Multiplicative (ZP P)).toAdd
    rw [D.residueDegree_nsmul_normalizedDegree H]
    simpa using congrArg Multiplicative.toAdd hk

end DegreeData

end

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace NT0314ActualUseProvedZHatSubgroupClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
open Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable def modelEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

theorem zhatModel_addSubgroup_eq_nsmul_range
    (J : AddSubgroup ZHatModel) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZHatModel) J.index).range := by
  let K : AddSubgroup (ZP Set.univ) := J.map modelEquiv.toAddMonoidHom
  have hindex : K.index = J.index := J.index_map_equiv modelEquiv
  have hK : K = (nsmulAddMonoidHom (α := ZP Set.univ) K.index).range :=
    zp_addSubgroup_eq_nsmul_range Set.univ K (hindex ▸ hJ)
  apply AddSubgroup.ext
  intro z
  have hz : z ∈ J ↔ modelEquiv z ∈ K := by
    simp [K]
  rw [hz, hK, hindex]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv.symm w, ?_⟩
    simpa only [map_nsmul, AddEquiv.symm_apply_apply] using
      congrArg modelEquiv.symm hw
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv w, ?_⟩
    simpa only [map_nsmul] using congrArg modelEquiv hw

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The actual stabilizer degree lies in the image of multiplication by its
absolute residue degree. -/
theorem normalized_stabilizer_degree_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G) := by
  have hclass := zhatModel_addSubgroup_eq_nsmul_range (dImg G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  have hmem : d (σ : G) ∈ dImg G d x := by
    apply AddSubgroup.subset_closure
    exact ⟨σ.1, σ.2, rfl⟩
  rw [hclass] at hmem
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

end NT0314ActualUseProvedZHatSubgroupClassification


set_option autoImplicit true



/- Proof-only bridge adapted from `degree_index_ne_zero` in
   solutions/Neukirch_ANT_IV_6_Ex17.lean. -/
namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

end NT0314Bridge

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The closure in `dImg` is redundant because the stabilizer image is a subgroup. -/
theorem dImg_eq_stabilizer_image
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

end NT0314ActualExistence

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u

theorem zhat_nsmul_injective (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun z : ZHatModel => n • z) := by
  intro a b hab
  funext p
  exact (IsAddTorsionFree.nsmul_right_injective hn) (congrFun hab p)

end NT0314Bridge

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The normalization equation determines values on stabilizer classes. -/
theorem normalized_generator_unique
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (δ₁ δ₂ : GModulationHom G P Z)
    (h₁ : IsNormalizedDegreeMap G d P Z ιP ιZ δ₁)
    (h₂ : IsNormalizedDegreeMap G d P Z ιP ιZ δ₂)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    δ₁.app X ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ))) =
      δ₂.app X ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ))) := by
  apply (ιZ X hX).injective
  apply zhat_nsmul_injective (absoluteDegree G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  exact (h₁ X hX x σ).trans (h₂ X hX x σ).symm

end NT0314Bridge

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The normalization equation pins down any pointwise homomorphism completely. -/
theorem normalized_point_hom_unique
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier)
    (φ ψ : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      ZHatModel)
    (hφ : ∀ σ : ↥(MulAction.stabilizer G x),
      absoluteDegree G d x • φ (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G))
    (hψ : ∀ σ : ↥(MulAction.stabilizer G x),
      absoluteDegree G d x • ψ (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G)) :
    φ = ψ := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  apply zhat_nsmul_injective (absoluteDegree G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  exact (hφ σ).trans (hψ σ).symm

end NT0314Bridge

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Algebraic division of the degree on one point stabilizer. The range hypothesis
is supplied by the finite-index subgroup classification of the profinite integers. -/
noncomputable def normalizedStabilizerHom
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := by
  classical
  let n := absoluteDegree G d x
  have hinj : Function.Injective (fun z : ZHatModel => n • z) :=
    NT0314Bridge.zhat_nsmul_injective n hn
  let φ : Additive ↥(MulAction.stabilizer G x) → ZHatModel :=
    fun σ => Classical.choose (hr σ.toMul)
  have hφ (σ : Additive ↥(MulAction.stabilizer G x)) :
      n • φ σ = d (σ.toMul : G) := Classical.choose_spec (hr σ.toMul)
  exact {
    toFun := φ
    map_zero' := by
      apply hinj
      change n • φ 0 = n • (0 : ZHatModel)
      rw [nsmul_zero, hφ]
      change d (1 : G) = 0
      have h := hd 1 1
      simp only [one_mul] at h
      linear_combination -h
    map_add' := by
      intro a b
      apply hinj
      change n • φ (a + b) = n • (φ a + φ b)
      rw [hφ, nsmul_add, hφ, hφ]
      exact hd (a.toMul : G) (b.toMul : G)
  }

end NT0314ActualExistence

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

private instance stabilizerCompact (X : BSet G) (x : X.carrier) :
    CompactSpace ↥(MulAction.stabilizer G x) :=
  isCompact_iff_compactSpace.mp
    ((MulAction.stabilizer G x).isClosed_of_isOpen (X.cont x)).isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem normalizedStabilizerHom_continuous
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Continuous (normalizedStabilizerHom G d hd X x hn hr) := by
  let n := absoluteDegree G d x
  have he : Topology.IsEmbedding (fun z : ZHatModel => n • z) :=
    ((continuous_nsmul n).isClosedEmbedding
      (NT0314Bridge.zhat_nsmul_injective n hn)).isEmbedding
  apply he.continuous_iff.mpr
  have hfun : (fun σ : Additive ↥(MulAction.stabilizer G x) =>
      n • normalizedStabilizerHom G d hd X x hn hr σ) =
      fun σ => d (σ.toMul : G) := by
    funext σ
    exact Classical.choose_spec (hr σ.toMul)
  change Continuous (fun σ : Additive ↥(MulAction.stabilizer G x) =>
    n • normalizedStabilizerHom G d hd X x hn hr σ)
  rw [hfun]
  exact hd_cont.comp (continuous_subtype_val.comp continuous_toAdd)

noncomputable def normalizedTopAbelianizationHom
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      ZHatModel := by
  let φ := normalizedStabilizerHom G d hd X x hn hr
  let f : ↥(MulAction.stabilizer G x) →* Multiplicative ZHatModel :=
    { toFun := fun σ => Multiplicative.ofAdd (φ (Additive.ofMul σ))
      map_one' := φ.map_zero
      map_mul' := fun σ τ => φ.map_add _ _ }
  have hf : Continuous f := by
    exact continuous_ofAdd.comp
      ((normalizedStabilizerHom_continuous G d hd hd_cont X x hn hr).comp
        continuous_toAdd)
  letI : T1Space (Multiplicative ZHatModel) := inferInstance
  exact (topAbelianizationLift f hf).toAdditive

omit [CompactSpace G] [T2Space G] in
theorem normalizedTopAbelianizationHom_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    absoluteDegree G d x • normalizedTopAbelianizationHom G d hd hd_cont X x hn hr
      (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G) := by
  change absoluteDegree G d x • normalizedStabilizerHom G d hd X x hn hr
    (Additive.ofMul σ) = d (σ : G)
  exact Classical.choose_spec (hr σ)

end NT0314ActualExistence

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem normalizedStabilizerHom_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    absoluteDegree G d x •
      normalizedStabilizerHom G d hd X x hn hr (Additive.ofMul σ) = d (σ : G) := by
  exact Classical.choose_spec (hr σ)

end NT0314ActualExistence


namespace NT0314ActualExistence

theorem transfer_comp_abelian_pow {K B : Type*} [Group K] [CommGroup B]
    (H : Subgroup K) [H.FiniteIndex] (f : K →* B) (g : K) :
    MonoidHom.transfer (f.comp H.subtype) g = f g ^ H.index := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  rw [LeanNTBench.ClassField.Sec6B.IV_6_ex20.transfer_eq_prod_representatives
    H (f.comp H.subtype) (fun q : K ⧸ H => q.out)
    (fun q => Quotient.out_eq q) g]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]
  have hperm : (∏ q : K ⧸ H, f (Quotient.out (g⁻¹ • q))) =
      ∏ q : K ⧸ H, f (Quotient.out q) := by
    exact Fintype.prod_equiv (MulAction.toPerm g⁻¹)
      (fun q : K ⧸ H => f (Quotient.out (g⁻¹ • q)))
      (fun q : K ⧸ H => f (Quotient.out q)) (fun q => rfl)
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hperm]
  simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end NT0314ActualExistence


namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem dImg_le_of_map
    (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  rintro z ⟨σ, hσ, rfl⟩
  exact ⟨σ, stabilizer_le_map G f x hσ, rfl⟩

theorem absoluteDegree_factor
    (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    inertiaDeg G d f x * absoluteDegree G d (f.1 x) =
      absoluteDegree G d x := by
  exact AddSubgroup.relIndex_mul_index (dImg_le_of_map G d f x)

end NT0314ActualExistence


namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_push_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
      ((orbitTopAbelianizationPush G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
      inertiaDeg G d f x •
        normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
          (Additive.ofMul (QuotientGroup.mk σ)) := by
  let σY : ↥(MulAction.stabilizer G (f.1 x)) :=
    ⟨σ.1, stabilizer_le_map G f x σ.2⟩
  have hpush : (orbitTopAbelianizationPush G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ)) =
      Additive.ofMul (QuotientGroup.mk σY) := rfl
  rw [hpush]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d (f.1 x)) hnY
  change absoluteDegree G d (f.1 x) • _ = absoluteDegree G d (f.1 x) •
    (inertiaDeg G d f x • _)
  rw [smul_smul, mul_comm (absoluteDegree G d (f.1 x)) (inertiaDeg G d f x),
    absoluteDegree_factor G d f x]
  exact (normalizedTopAbelianizationHom_spec G d hd hd_cont Y (f.1 x)
    hnY hrY σY).trans
      (normalizedTopAbelianizationHom_spec G d hd hd_cont X x hnX hrX σ).symm

end NT0314ActualExistence




namespace NT0314IndexNormalized
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem stabilizer_index_mul_absoluteDegree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) *
      absoluteDegree G d (f.1 x) =
      ramIdx G d hd f x * absoluteDegree G d x := by
  rw [NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d hd f x]
  rw [← NT0314ActualExistence.absoluteDegree_factor G d f x]
  ac_rfl

end NT0314IndexNormalized



namespace NT0314TransferMap

theorem transfer_comp {K A B : Type*} [Group K] [CommGroup A] [CommGroup B]
    (H : Subgroup K) [H.FiniteIndex] (φ : H →* A) (f : A →* B) (g : K) :
    f (MonoidHom.transfer φ g) = MonoidHom.transfer (f.comp φ) g := by
  classical
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g, MonoidHom.transfer_def (f.comp φ) T g]
  change f (Subgroup.leftTransversals.diff φ T (g • T)) =
    Subgroup.leftTransversals.diff (f.comp φ) T (g • T)
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

end NT0314TransferMap



namespace NT0314TransferNorm
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem transfer_degree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    absoluteDegree G d x •
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      ((orbitTopAbelianizationPull G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) • d (σ : G) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let hHK : H ≤ K := stabilizer_le_map G f x
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (f.1 x)) (X.cont x)
  let φ : H →* Multiplicative ZHatModel :=
    { toFun := fun s => Multiplicative.ofAdd (d (s : G))
      map_one' := by
        apply Multiplicative.ext
        have h := hd 1 1
        simp only [one_mul] at h
        change d (1 : G) = 0
        linear_combination -h
      map_mul' := fun a b => hd (a : G) (b : G) }
  let ψ : K →* Multiplicative ZHatModel :=
    { toFun := fun s => Multiplicative.ofAdd (d (s : G))
      map_one' := φ.map_one
      map_mul' := fun a b => hd (a : G) (b : G) }
  have htrans := NT0314ActualExistence.transfer_comp_abelian_pow (H.subgroupOf K) ψ σ
  change MonoidHom.transfer (ψ.comp (H.subgroupOf K).subtype) σ =
      ψ σ ^ (H.subgroupOf K).index at htrans
  let n := absoluteDegree G d x
  let D : TopologicalAbelianization H →* Multiplicative ZHatModel :=
    (nsmulAddMonoidHom (α := ZHatModel) n).toMultiplicative.comp
      (NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX).toMultiplicativeRight
  have hD (s : H) : D (QuotientGroup.mk s) = φ s := by
    apply Multiplicative.ext
    exact NT0314ActualExistence.normalizedTopAbelianizationHom_spec
      G d hd hd_cont X x hnX hrX s
  let Q : H.subgroupOf K →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom
  have hDQ : D.comp Q = ψ.comp (H.subgroupOf K).subtype := by
    apply MonoidHom.ext
    intro s
    exact hD ((Subgroup.subgroupOfEquivOfLe hHK) s)
  have htm := NT0314TransferMap.transfer_comp (H.subgroupOf K) Q D σ
  rw [hDQ] at htm
  have heval : D ((orbitTopAbelianizationPull G K H hHK
      (Y.cont (f.1 x)) (X.cont x)) (QuotientGroup.mk σ)) =
      D (MonoidHom.transfer Q σ) := rfl
  rw [← htm, ← heval] at htrans
  have hadd := congrArg Multiplicative.toAdd htrans
  change n • NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
    ((orbitTopAbelianizationPull G K H hHK (Y.cont (f.1 x)) (X.cont x)).toAdditive
      (Additive.ofMul (QuotientGroup.mk σ))) =
    (H.subgroupOf K).index • d (σ : G) at hadd
  simpa only [n, H, K, Subgroup.relIndex] using hadd

end NT0314TransferNorm



namespace NT0314PullArithmetic
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull_of_transfer_degree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (σ : ↥(MulAction.stabilizer G (f.1 x))) (a b : ZHatModel)
    (htransfer : absoluteDegree G d x • a =
      (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) • d (σ : G))
    (hnormal : absoluteDegree G d (f.1 x) • b = d (σ : G)) :
    a = ramIdx G d hd f x • b := by
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d x) hnX
  change absoluteDegree G d x • a = absoluteDegree G d x • (ramIdx G d hd f x • b)
  rw [htransfer, ← hnormal, smul_smul]
  conv_rhs => rw [smul_smul]
  rw [mul_comm (absoluteDegree G d x) (ramIdx G d hd f x)]
  rw [← NT0314IndexNormalized.stabilizer_index_mul_absoluteDegree G d hd f x]

end NT0314PullArithmetic



namespace NT0314NormalizedPull
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      ((orbitTopAbelianizationPull G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
      ramIdx G d hd f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
          (Additive.ofMul (QuotientGroup.mk σ)) := by
  apply NT0314PullArithmetic.normalized_pull_of_transfer_degree G d hd f x hnX σ
  · exact NT0314TransferNorm.transfer_degree G d hd hd_cont f x hnX hrX σ
  · exact NT0314ActualExistence.normalizedTopAbelianizationHom_spec
      G d hd hd_cont Y (f.1 x) hnY hrY σ

end NT0314NormalizedPull



namespace NT0314NormalizedNaturality
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x)))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      (pointAbelianizationPull G f x a) =
      ramIdx G d hd f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact NT0314NormalizedPull.normalized_pull_generator G d hd hd_cont f x
    hnX hnY hrX hrY σ

theorem normalized_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
      (pointAbelianizationPush G f x a) =
      inertiaDeg G d f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact NT0314ActualExistence.normalized_push_generator G d hd hd_cont f x
    hnX hnY hrX hrY σ

end NT0314NormalizedNaturality



/- Proof-only quotient construction adapted from the cokernel modulation in
   `solutions/Neukirch_ANT_IV_6_Ex9.lean`. -/
namespace NT0314QuotientModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

structure Submodulation (M : GModulation G) where
  obj : ∀ X : BSet G, AddSubgroup (M.obj X)
  pull : ∀ {X Y : BSet G} (f : X ⟶ Y),
    ∀ a ∈ obj Y, M.pull f a ∈ obj X
  push : ∀ {X Y : BSet G} (f : X ⟶ Y),
    ∀ a ∈ obj X, M.push f a ∈ obj Y
  additive : ∀ {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z),
    IsDisjointUnion G X Y Z i j →
    ∀ a : M.obj Z, a ∈ obj Z ↔ M.pull i a ∈ obj X ∧ M.pull j a ∈ obj Y

variable (M : GModulation G) (N : Submodulation M)

private def quotientPull {X Y : BSet G} (f : X ⟶ Y) :
    (M.obj Y ⧸ N.obj Y) →+ (M.obj X ⧸ N.obj X) :=
  QuotientAddGroup.map _ _ (M.pull f) (N.pull f)

private def quotientPush {X Y : BSet G} (f : X ⟶ Y) :
    (M.obj X ⧸ N.obj X) →+ (M.obj Y ⧸ N.obj Y) :=
  QuotientAddGroup.map _ _ (M.push f) (N.push f)

noncomputable def quotientModulation : GModulation G where
  obj X := AddCommGrpCat.of (M.obj X ⧸ N.obj X)
  pull := quotientPull M N
  push := quotientPush M N
  pull_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.pull_id X))
  push_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.push_id X))
  pull_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.pull_comp f g))
  push_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.push_comp f g))
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        apply QuotientAddGroup.eq.mpr
        apply (N.additive i j hij (-a + b)).mpr
        constructor
        · simpa only [map_neg, map_add] using
            QuotientAddGroup.eq.mp (congrArg Prod.fst hab)
        · simpa only [map_neg, map_add] using
            QuotientAddGroup.eq.mp (congrArg Prod.snd hab)
    · rintro ⟨a, b⟩
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        obtain ⟨c, hc⟩ := (M.additive i j hij).2 (a, b)
        refine ⟨QuotientAddGroup.mk' _ c, ?_⟩
        exact Prod.ext
          (congrArg (QuotientAddGroup.mk' _) (congrArg Prod.fst hc))
          (congrArg (QuotientAddGroup.mk' _) (congrArg Prod.snd hc))
  mackey g' f' f g hc := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q)
      (M.mackey g' f' f g hc))

end NT0314QuotientModulation



namespace NT0314NormalizedSurjective
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalizedTopAbelianizationHom_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hsurj : Function.Surjective d)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Function.Surjective
      (NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hn hr) := by
  intro z
  have hclass :=
    NT0314ActualUseProvedZHatSubgroupClassification.zhatModel_addSubgroup_eq_nsmul_range
      (dImg G d x) hn
  have hz : absoluteDegree G d x • z ∈ dImg G d x := by
    rw [hclass]
    exact ⟨z, rfl⟩
  have himg : (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) :=
    NT0314ActualExistence.dImg_eq_stabilizer_image G d hd x
  change absoluteDegree G d x • z ∈ (dImg G d x : Set ZHatModel) at hz
  rw [himg] at hz
  obtain ⟨σ, hσ, hσz⟩ := hz
  refine ⟨Additive.ofMul (QuotientGroup.mk (⟨σ, hσ⟩ :
    ↥(MulAction.stabilizer G x))), ?_⟩
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d x) hn
  change absoluteDegree G d x • _ = absoluteDegree G d x • z
  rw [NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hn hr]
  exact hσz

end NT0314NormalizedSurjective



namespace NT0314OrbitDegreeMap
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/- Adapted from `degree_index_ne_zero` in
   `.workspace/tmp/NT0314ActualExistenceFromReciprocityFamily.lean`. -/
theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

noncomputable def orbitDegreeMap
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    orbitAbelianization G X →+ (∀ _ : orbitIndex G X, ZHatModel) := by
  classical
  let h (o : orbitIndex G X) :
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G X o))) →+ ZHatModel :=
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
      (orbitRepresentative G X o)
      (degree_index_ne_zero G d hd hd_surj X (orbitRepresentative G X o))
      (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
        G d hd hd_surj X (orbitRepresentative G X o))
  exact {
    toFun := fun a o => h o (a o)
    map_zero' := by funext o; exact (h o).map_zero
    map_add' := by intro a b; funext o; exact (h o).map_add (a o) (b o)
  }

theorem orbitDegreeMap_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    Function.Surjective (orbitDegreeMap G d hd hd_cont hd_surj X) := by
  classical
  intro z
  have h (o : orbitIndex G X) :
      ∃ a : Additive (TopologicalAbelianization
          ↥(MulAction.stabilizer G (orbitRepresentative G X o))),
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
          (orbitRepresentative G X o)
          (degree_index_ne_zero G d hd hd_surj X (orbitRepresentative G X o))
          (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
            G d hd hd_surj X (orbitRepresentative G X o)) a = z o :=
    NT0314NormalizedSurjective.normalizedTopAbelianizationHom_surjective G d hd
      hd_cont hd_surj X (orbitRepresentative G X o) _ _ (z o)
  refine ⟨fun o => Classical.choose (h o), ?_⟩
  funext o
  exact Classical.choose_spec (h o)

end NT0314OrbitDegreeMap



namespace NT0314ConjDegree
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem d_conj (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (g s : G) :
    d (g * s * g⁻¹) = d s := by
  have h0 := hd 1 1
  simp only [one_mul] at h0
  rw [hd, hd]
  have : d g + d g⁻¹ = 0 := by
    have h := hd g g⁻¹
    simp only [mul_inv_cancel] at h
    rw [show d (1 : G) = 0 by linear_combination -h0] at h
    exact h.symm
  calc
    d g + d s + d g⁻¹ = (d g + d g⁻¹) + d s := by abel
    _ = d s := by rw [this, zero_add]

theorem dImg_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (g : G) :
    dImg G d (g • x) = dImg G d x := by
  apply AddSubgroup.ext
  intro z
  change z ∈ (dImg G d (g • x) : Set ZHatModel) ↔
    z ∈ (dImg G d x : Set ZHatModel)
  rw [NT0314ActualExistence.dImg_eq_stabilizer_image G d hd (g • x),
    NT0314ActualExistence.dImg_eq_stabilizer_image G d hd x]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have ht : g⁻¹ * s * g ∈ MulAction.stabilizer G x := by
      change (g⁻¹ * s * g) • x = x
      have hsm : s • (g • x) = g • x := hs
      calc
        (g⁻¹ * s * g) • x = g⁻¹ • (s • (g • x)) := by simp [mul_smul]
        _ = x := by rw [hsm, inv_smul_smul]
    have hz : d s = d (g⁻¹ * s * g) := by
      simpa only [inv_inv] using (d_conj G d hd g⁻¹ s).symm
    rw [hz]
    exact ⟨_, ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have ht : g * s * g⁻¹ ∈ MulAction.stabilizer G (g • x) := by
      exact (stabilizerConj G x g ⟨s, hs⟩).2
    rw [← d_conj G d hd g s]
    exact ⟨_, ht, rfl⟩

theorem absoluteDegree_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (g : G) :
    absoluteDegree G d (g • x) = absoluteDegree G d x := by
  unfold absoluteDegree
  rw [dImg_conj G d hd x g]

theorem normalized_conj_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x : X.carrier) (g : G)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnGX : absoluteDegree G d (g • x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrGX : ∀ σ : ↥(MulAction.stabilizer G (g • x)),
      ∃ z : ZHatModel, absoluteDegree G d (g • x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X (g • x) hnGX hrGX
      ((orbitTopAbelianizationConj G x g).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      (Additive.ofMul (QuotientGroup.mk σ)) := by
  have hq : (orbitTopAbelianizationConj G x g).toAdditive
      (Additive.ofMul (QuotientGroup.mk σ)) =
    Additive.ofMul (QuotientGroup.mk (stabilizerConj G x g σ)) := rfl
  rw [hq]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d (g • x)) hnGX
  change absoluteDegree G d (g • x) • _ = absoluteDegree G d (g • x) • _
  have hleft := NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X (g • x) hnGX hrGX (stabilizerConj G x g σ)
  rw [absoluteDegree_conj G d hd x g] at hleft ⊢
  rw [hleft, NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hnX hrX]
  exact d_conj G d hd g σ

theorem normalized_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x : X.carrier) (g : G)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnGX : absoluteDegree G d (g • x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrGX : ∀ σ : ↥(MulAction.stabilizer G (g • x)),
      ∃ z : ZHatModel, absoluteDegree G d (g • x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X (g • x) hnGX hrGX
      ((orbitTopAbelianizationConj G x g).toAdditive a) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact normalized_conj_generator G d hd hd_cont x g hnX hnGX hrX hrGX σ

theorem normalized_pointConjEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d y ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G y),
      ∃ z : ZHatModel, absoluteDegree G d y • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X y hnY hrY
      (pointConjEquiv G x y hxy a) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  let g := (Classical.choose hxy)⁻¹
  have hy : g • x = y := by
    have h := Classical.choose_spec hxy
    change Classical.choose hxy • y = x at h
    rw [← h, inv_smul_smul]
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  have hq : pointConjEquiv G x y hxy (Additive.ofMul (QuotientGroup.mk σ)) =
      Additive.ofMul (QuotientGroup.mk
        ((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm σ)) := rfl
  rw [hq]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d y) hnY
  change absoluteDegree G d y • _ = absoluteDegree G d y • _
  have hdeg : absoluteDegree G d y = absoluteDegree G d x := by
    rw [← hy]
    exact absoluteDegree_conj G d hd x g
  have hleft := NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X y hnY hrY
      ((MulAction.stabilizerEquivStabilizer (Classical.choose_spec hxy).symm).symm σ)
  rw [hdeg] at hleft ⊢
  rw [hleft, NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hnX hrX]
  simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
  change d (g * (σ : G) * g⁻¹) = d (σ : G)
  exact d_conj G d hd g σ

end NT0314ConjDegree



namespace NT0314OrbitDegreePoint
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitDegreeMap_at_point
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (x : X.carrier) (a : orbitAbelianization G X) :
    NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a (Quotient.mk _ x) =
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (orbitPointProjection G X x a) := by
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hr : MulAction.orbitRel G X.carrier r x :=
    Quotient.exact (Quotient.out_eq o)
  exact (NT0314ConjDegree.normalized_pointConjEquiv G d hd hd_cont r x hr
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X r)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X r)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x) (a o)).symm

end NT0314OrbitDegreePoint



namespace NT0314DegreeKernel
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem mem_orbitDegreeMap_ker_iff
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (a : orbitAbelianization G X) :
    a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker ↔
      ∀ x : X.carrier,
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x
          (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
          (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
            G d hd hd_surj X x)
          (orbitPointProjection G X x a) = 0 := by
  constructor
  · intro ha x
    have hp := NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x a
    rw [show NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
      from ha] at hp
    exact hp.symm
  · intro ha
    change NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
    funext o
    have hp := NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj
      X (orbitRepresentative G X o) a
    have ho : (Quotient.mk _ (orbitRepresentative G X o) : orbitIndex G X) = o :=
      Quotient.out_eq o
    rw [ho] at hp
    simpa using hp.trans (ha (orbitRepresentative G X o))

theorem orbitDegreeKernel_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (a : orbitAbelianization G Y)
    (ha : a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker) :
    orbitAbelianizationPull G f a ∈
      (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker := by
  apply (mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj X _).mpr
  intro x
  rw [orbitPointProjection_pull G f x a]
  rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x))]
  rw [(mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj Y a).mp ha (f.1 x)]
  exact smul_zero _

end NT0314DegreeKernel



namespace NT0314DegreeKernelPush
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem component_degree_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X)
    (a : Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o)))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y
      (orbitRepresentative G Y (orbitIndexMap G f o))
      (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y
        (orbitRepresentative G Y (orbitIndexMap G f o)))
      (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
        G d hd hd_surj Y (orbitRepresentative G Y (orbitIndexMap G f o)))
      (orbitComponentPush G f o a) =
    inertiaDeg G d f (orbitRepresentative G X o) •
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
        (orbitRepresentative G X o)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X
          (orbitRepresentative G X o))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X (orbitRepresentative G X o)) a := by
  let x := orbitRepresentative G X o
  let y := orbitRepresentative G Y (orbitIndexMap G f o)
  have hxy := orbitRepresentative_map_related G f o
  change NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y y _ _
    (pointConjEquiv G (f.1 x) y hxy (pointAbelianizationPush G f x a)) = _
  rw [NT0314ConjDegree.normalized_pointConjEquiv G d hd hd_cont (f.1 x) y hxy
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y y)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y y)]
  exact NT0314NormalizedNaturality.normalized_push G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x)) a

theorem orbitDegreeKernel_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (a : orbitAbelianization G X)
    (ha : a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker) :
    orbitAbelianizationPush G f a ∈
      (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  change NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y
    (orbitAbelianizationPush G f a) = 0
  funext p
  let ψ := NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y
    (orbitRepresentative G Y p)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (orbitRepresentative G Y p))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (orbitRepresentative G Y p))
  change ψ ((orbitAbelianizationPush G f a) p) = 0
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro o _
  split_ifs with h
  · subst p
    rw [component_degree_push G d hd hd_cont hd_surj f o (a o)]
    have hs : NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a o = 0 :=
      congrFun (show NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
        from ha) o
    change NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
      (orbitRepresentative G X o) _ _ (a o) = 0 at hs
    rw [hs, smul_zero]
  · exact map_zero ψ

end NT0314DegreeKernelPush



namespace NT0314DegreeKernelAdditive
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem ramIdx_of_injective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    ramIdx G d hd f x = 1 := by
  have hs : MulAction.stabilizer G x = MulAction.stabilizer G (f.1 x) := by
    apply le_antisymm (stabilizer_le_map G f x)
    intro σ hσ
    apply hf
    rw [f.2 σ x]
    exact hσ
  unfold ramIdx inertiaSub
  rw [← hs]
  exact Subgroup.relIndex_self _

theorem orbitDegreeKernel_additive
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (hij : IsDisjointUnion G X Y Z i j) (a : orbitAbelianization G Z) :
    a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Z).ker ↔
      orbitAbelianizationPull G i a ∈
        (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker ∧
      orbitAbelianizationPull G j a ∈
        (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker := by
  constructor
  · intro ha
    exact ⟨NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj i a ha,
      NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj j a ha⟩
  · rintro ⟨hi, hj⟩
    apply (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj Z a).mpr
    intro z
    rcases hij.2.2.1 z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst z
      have hp := (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont
        hd_surj X (orbitAbelianizationPull G i a)).mp hi x
      rw [orbitPointProjection_pull G i x a] at hp
      rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont i x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Z (i.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Z (i.1 x))] at hp
      rw [ramIdx_of_injective G d hd i hij.1 x, one_smul] at hp
      exact hp
    · subst z
      have hp := (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont
        hd_surj Y (orbitAbelianizationPull G j a)).mp hj y
      rw [orbitPointProjection_pull G j y a] at hp
      rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont j y
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y y)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Z (j.1 y))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y y)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Z (j.1 y))] at hp
      rw [ramIdx_of_injective G d hd j hij.2.1 y, one_smul] at hp
      exact hp

end NT0314DegreeKernelAdditive



namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def degreeKernelSubmodulation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    NT0314QuotientModulation.Submodulation (piAbModulation G) where
  obj X := (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker
  pull f a ha := NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj f a ha
  push f a ha := NT0314DegreeKernelPush.orbitDegreeKernel_push G d hd hd_cont hd_surj f a ha
  additive i j hij a := NT0314DegreeKernelAdditive.orbitDegreeKernel_additive
    G d hd hd_cont hd_surj i j hij a

noncomputable def zModulation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) : GModulation G :=
  NT0314QuotientModulation.quotientModulation (piAbModulation G)
    (degreeKernelSubmodulation G d hd hd_cont hd_surj)

noncomputable def zOrbitEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    (zModulation G d hd hd_cont hd_surj).obj X ≃+
      (∀ _ : orbitIndex G X, ZHatModel) :=
  QuotientAddGroup.liftEquiv _
    (NT0314OrbitDegreeMap.orbitDegreeMap_surjective G d hd hd_cont hd_surj X) rfl

noncomputable def zConnectedEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (hX : IsConn G X) :
    (zModulation G d hd hd_cont hd_surj).obj X ≃+ ZHatModel := by
  letI := orbitIndex_subsingleton G X hX
  let o : orbitIndex G X := Quotient.mk _ hX.1.some
  letI : Unique (orbitIndex G X) := ⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩
  exact (zOrbitEquiv G d hd hd_cont hd_surj X).trans
    (AddEquiv.piUnique (fun _ : orbitIndex G X => ZHatModel))

end NT0314ZModulation

namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem zConnectedEquiv_mk
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (a : orbitAbelianization G X) :
    zConnectedEquiv G d hd hd_cont hd_surj X hX
      (QuotientAddGroup.mk' _ a) =
      NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a
        (Quotient.mk _ x) := by
  letI := orbitIndex_subsingleton G X hX
  simp only [zConnectedEquiv, zOrbitEquiv, AddEquiv.trans_apply]
  exact congrArg (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a)
    (Subsingleton.elim _ _)

end NT0314ZModulation

namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem zModulation_isZHatMod
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IV_6_ex15.IsZHatMod G d hd (zModulation G d hd hd_cont hd_surj)
      (zConnectedEquiv G d hd hd_cont hd_surj) := by
  intro X Y hX hY f x
  constructor
  · intro c
    induction c using QuotientAddGroup.induction_on with | H a =>
      change zConnectedEquiv G d hd hd_cont hd_surj X hX
        (QuotientAddGroup.mk' _ (orbitAbelianizationPull G f a)) =
          ramIdx G d hd f x • zConnectedEquiv G d hd hd_cont hd_surj Y hY
            (QuotientAddGroup.mk' _ a)
      rw [zConnectedEquiv_mk G d hd hd_cont hd_surj X hX x,
        zConnectedEquiv_mk G d hd hd_cont hd_surj Y hY (f.1 x)]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj Y (f.1 x)]
      rw [orbitPointProjection_pull G f x a]
      exact NT0314NormalizedNaturality.normalized_pull G d hd hd_cont f x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y (f.1 x)) (orbitPointProjection G Y (f.1 x) a)
  · intro c
    induction c using QuotientAddGroup.induction_on with | H a =>
      change zConnectedEquiv G d hd hd_cont hd_surj Y hY
        (QuotientAddGroup.mk' _ (orbitAbelianizationPush G f a)) =
          inertiaDeg G d f x • zConnectedEquiv G d hd hd_cont hd_surj X hX
            (QuotientAddGroup.mk' _ a)
      rw [zConnectedEquiv_mk G d hd hd_cont hd_surj Y hY (f.1 x),
        zConnectedEquiv_mk G d hd hd_cont hd_surj X hX x]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj Y (f.1 x)]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x]
      rw [orbitPointProjection_push_connected G hX f x a]
      exact NT0314NormalizedNaturality.normalized_push G d hd hd_cont f x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y (f.1 x)) (orbitPointProjection G X x a)

end NT0314ZModulation




/- Adapted from the finite-orbit comparison proof in
   `solutions/Neukirch_ANT_IV_6_Ex11.lean`. -/

end NT0319CounterexampleZMod

namespace NT0319R3ConcreteCounterexample
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0318R5A5GraphModel NT0318R5A5DegreeComparison
noncomputable section
local instance : TopologicalSpace NT0318R5A5Generators.A5 := ⊥
local instance : DiscreteTopology NT0318R5A5Generators.A5 := ⟨rfl⟩
local instance : Group.IsPerfect NT0318R5A5Generators.A5 :=
  ⟨commutator_alternatingGroup_eq_top (by decide)⟩

theorem d_continuous : Continuous d := continuous_snd

/-- All original hypotheses are instantiated; the exact Ex20 conclusion is false.
The group is A5 × Ẑ with degree projection to the second factor. -/
theorem counterexample :
    ∃ (Z : GModulation G)
      (ιZ : ∀ X : BSet G, IsConn G X → Z.obj X ≃+ ZHatModel)
      (hZ : IV_6_ex15.IsZHatMod G d d_hom Z ιZ)
      (B : GModulation G) (w : GModulationHom G B Z),
      IV_6_ex17.IsHenselianVal G d d_hom Z ιZ hZ B w ∧
      IV_6_ex18.Hyp18 G d d_hom Z B w ∧
      IV_6_ex19.Hyp19 G B ∧
      ∃ (P : GModulation G)
        (ιP : ∀ X : BSet G, IsConn G X → ∀ x : X.carrier,
          P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))),
        IsPiAbModulation G P ιP ∧
        ∃ (Ahat : GModulation G) (cmpl : GModulationHom G B Ahat),
          IsUniversalNormCompletion G B Ahat cmpl ∧
          ¬ (∃ (Theta : GModulationHom G B P) (Psi : GModulationHom G Ahat P),
            (∀ X : BSet G, IsConn G X →
              (Theta.app X).ker =
                ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (B.push f).range) ∧
            (∀ X : BSet G, Function.Bijective (Psi.app X)) ∧
            (∀ X : BSet G, (Psi.app X).comp (cmpl.app X) = Theta.app X)) := by
  let Z := NT0314ZModulation.zModulation G d d_hom d_continuous d_surjective
  let ιZ := NT0314ZModulation.zConnectedEquiv G d d_hom d_continuous d_surjective
  have hZ := NT0314ZModulation.zModulation_isZHatMod G d d_hom d_continuous d_surjective
  refine ⟨Z,ιZ,hZ,?_⟩
  exact NT0319R3BaseExistenceReduction.conditional_counterexample NT0318R5A5Generators.A5
    NT0319R3A5.even_card d d_hom d_continuous d_surjective Z ιZ hZ A
    (NT0319R3GraphValuedBase.valuation Z ιZ hZ)
    (NT0319R3GraphValuedBase.henselian Z ιZ hZ)
    (NT0319R3GraphValuedBase.hyp18 Z ιZ hZ) NT0318R5A5GraphModel.hyp19
end
end NT0319R3ConcreteCounterexample


namespace NT0319R3StatementAudit
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
universe u
/-- Exact Bench theorem type, with its leading parameters universally quantified.
Copied from Bench/hard_unproved/Neukirch_ANT_IV_6_Ex20.lean. -/
def ExactStatement (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] : Prop :=
  ∀
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18 G d hd Zmod A v) (h19 : IV_6_ex19.Hyp19 G A)
    -- the π^{ab}-modulation (Ex 12)
    (Pmod : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (hP : IsPiAbModulation G Pmod ιP)
    -- the completion Â of A with its completion homomorphism (Ex 14)
    (Ahat : GModulation G) (cmpl : GModulationHom G A Ahat)
    (hcompletion : IsUniversalNormCompletion G A Ahat cmpl),
    ∃ (Θ : GModulationHom G A Pmod) (Ψ : GModulationHom G Ahat Pmod),
      -- ker Θ = NA (modulation of universal norms) on connected objects
      (∀ X : BSet G, IsConn G X →
        (Θ.app X).ker =
          ⨅ (Y : BSet G) (g : Y ⟶ X) (_ : IsGaloisMap G g), (A.push g).range) ∧
      -- Ψ : Â ≅ π^{ab} is an isomorphism of modulations
      (∀ X : BSet G, Function.Bijective (Ψ.app X)) ∧
      -- Θ factors through the completion as Ψ (so Θ induces Â ⭢ π^{ab})
      (∀ X : BSet G, (Ψ.app X).comp (cmpl.app X) = Θ.app X)

noncomputable section
open NT0318R5A5GraphModel NT0318R5A5DegreeComparison NT0319R3ConcreteCounterexample
local instance : TopologicalSpace NT0318R5A5Generators.A5 := ⊥
local instance : DiscreteTopology NT0318R5A5Generators.A5 := ⟨rfl⟩
/-- The exact Bench theorem type is false for the concrete profinite group A5 × Ẑ. -/
theorem exact_statement_false : ¬ ExactStatement G := by
  intro h
  obtain ⟨Z,ιZ,hZ,B,w,hv,h18,h19,P,ιP,hP,Ahat,cmpl,hc,hbad⟩ := counterexample
  exact hbad (h d d_hom d_continuous d_surjective Z ιZ hZ B w hv h18 h19 P ιP hP Ahat cmpl hc)
end
end NT0319R3StatementAudit

/- A direct obstruction to the kernel clause, independent of completion comparison. -/
namespace NT0319R4KernelObstruction
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R3ConditionalObstruction NT0319R3PerfectCover NT0319R3AugmentedFormation

variable (H : Type) [Group H] [Finite H] [Nontrivial H]
  [TopologicalSpace H] [DiscreteTopology H]
  [Group.IsPerfect H] [IsTopologicalGroup H]

noncomputable abbrev G := H × Multiplicative ZHatModel

/-- No homomorphism into the stipulated `pi-ab` modulation can have the
universal-norm kernel on every connected object for the augmented modulation.
The argument uses only the one-point component of the kernel clause. -/
theorem no_kernel_map
    (A P : GModulation (G H))
    (ιP : ∀ X : BSet (G H), IsConn (G H) X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer (G H) x)))
    (Theta : GModulationHom (G H) (augmented H A) P)
    (hkernel : ∀ X : BSet (G H), IsConn (G H) X →
      (Theta.app X).ker =
        ⨅ (Y : BSet (G H)) (f : Y ⟶ X) (_ : IsGaloisMap (G H) f),
          ((augmented H A).push f).range) : False := by
  let B := Multiplicative ZHatModel
  let X := point H B
  have hX : IsConn (G H) X := point_connected H B
  obtain ⟨c, b, hb2, hbnot⟩ := augmented_torsion_not_norm H A
  have hTheta2 : (2 : ℕ) • Theta.app X b = 0 := by
    rw [← map_nsmul, hb2, map_zero]
  have hTheta0 : Theta.app X b = 0 :=
    piab_point_no_two_torsion H P ιP (Theta.app X b) hTheta2
  have hbker : b ∈ (Theta.app X).ker := AddMonoidHom.mem_ker.mpr hTheta0
  have hbnorm : b ∈
      ⨅ (Y : BSet (G H)) (f : Y ⟶ X) (_ : IsGaloisMap (G H) f),
        ((augmented H A).push f).range := by
    rw [← hkernel X hX]
    exact hbker
  have hall := (AddSubgroup.mem_iInf.mp hbnorm) c.source
  have hmaps := (AddSubgroup.mem_iInf.mp hall) c.map
  have hcover := (AddSubgroup.mem_iInf.mp hmaps) c.galois
  exact hbnot hcover

end NT0319R4KernelObstruction

/- Additional diagnosis: the summand violates the cohomological identity
for a connected non-Galois degree-five map. This does not claim that adding
that identity alone suffices to repair the full theorem. -/
namespace NT0319R3MissingCohomology
open LeanNTBench.ClassField.Sec6B IV_6_common IV_6_ex20 CategoryTheory
open NT0319R2FixedPointMackey NT0319R3PerfectCover
abbrev H := alternatingGroup (Fin 5)
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
abbrev G := H × Multiplicative ZHatModel

def cycle : H := ⟨Equiv.swap 0 1 * Equiv.swap 1 2 *
  Equiv.swap 2 3 * Equiv.swap 3 4,by
    change Equiv.Perm.sign _ = 1
    decide⟩

@[reducible] def five : BSet G where
  carrier := Fin 5
  act := { smul := fun g x => g.1.1 x
           one_smul := fun _ => rfl
           mul_smul := fun _ _ _ => rfl }
  cont x := by
    change IsOpen (Prod.fst ⁻¹' {g : H | g.1 x = x})
    exact (isOpen_discrete _).preimage continuous_fst

def cover : five ⟶ point H (Multiplicative ZHatModel) :=
  ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩

theorem five_connected : IsConn G five := by
  refine ⟨⟨0⟩,?_⟩
  intro x y
  have h : ∀ i j : Fin 5, ∃ n : Fin 5, (cycle ^ n.val).1 i = j := by decide
  obtain ⟨n,hn⟩ := h x y
  exact ⟨(cycle ^ n.val,1),hn⟩

theorem no_fixed : IsEmpty (FixedPoint (inertia H (Multiplicative ZHatModel)) five) := by
  refine ⟨fun x => ?_⟩
  have hx := x.2 (⟨(cycle,1),rfl⟩ : inertia H (Multiplicative ZHatModel))
  have h : ∀ i : Fin 5, cycle.1 i ≠ i := by decide
  exact h x.1 hx

theorem fiber_card :
    Nat.card {x : five.carrier // cover.1 x = PUnit.unit} = 5 := by
  calc
    _ = Nat.card (Fin 5) := Nat.card_congr {
      toFun := Subtype.val
      invFun := fun x => ⟨x,rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    _ = 5 := by simp

/-- The fixed-point summand satisfies the benchmark's Galois degree bound
but fails the stronger cohomological identity for a connected degree-five map. -/
theorem noncohomological :
    let E := modulation G (inertia H (Multiplicative ZHatModel))
    E.push cover (E.pull cover (oneClass H (Multiplicative ZHatModel))) ≠
      Nat.card {x : five.carrier // cover.1 x = PUnit.unit} •
        oneClass H (Multiplicative ZHatModel) := by
  classical
  dsimp only
  rw [fiber_card]
  intro h
  have hh := congrFun h (point_fixed H (Multiplicative ZHatModel))
  letI := no_fixed
  change (∑ x : FixedPoint (inertia H (Multiplicative ZHatModel)) five,
    if fixedMap (inertia H (Multiplicative ZHatModel)) cover x =
      point_fixed H (Multiplicative ZHatModel) then _ else 0) = _ at hh
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hh
  change (0 : ZMod 2) = (5 : ℕ) • (1 : ZMod 2) at hh
  exact (by decide : (0 : ZMod 2) ≠ (5 : ℕ) • (1 : ZMod 2)) hh
end NT0319R3MissingCohomology

#print axioms NT0319R3GraphValuedBase.integerData

#print axioms NT0319R3GraphValuedBase.henselian

#print axioms NT0319R3GraphValuedBase.hyp18

#print axioms NT0319R3ConcreteCounterexample.counterexample

#print axioms NT0319R3MissingCohomology.noncohomological

#print axioms NT0319R3StatementAudit.exact_statement_false

#print axioms NT0319R4KernelObstruction.no_kernel_map
