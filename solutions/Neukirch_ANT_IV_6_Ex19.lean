/- @problem
id:          NT-0318
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex19
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex19.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/328
upstream:
reviewed_by:
defects:     repaired 2026-10-23 (commit 2d5097c4f3): Hyp18All + Hyp19All;
             see metadata/NT-0318-source-audit.md.
-/
import Mathlib
import Common.ClassField.ModulationReciprocity

/-!
Complete proof of the repaired NT-0318 statement (2026-10-23).
The benchmark declaration is copied verbatim, with its proof replaced.

Proof: a stabilizer element of normalized degree one gives, through the
specified Frobenius formula, a reciprocity value of valuation one. The
all-Galois unit-norm clause and henselian decomposition make this value
generate the norm quotient. Hyp19All supplies equal finite cardinalities.
Thus the stronger hypotheses actually give the conclusion without using
the prime-degree premise. No conclusion is assumed about the given map.

Reused components: solutions/Neukirch_ANT_IV_6_Ex20.lean, including the
NT0317Open and NT0315ZHatClassification developments; original attribution
comments are retained. Counting reduction: NT0318RepairLevelIso.lean,
adapted there from Laplace's NT0319LLevelIso.lean.
-/

/- Proof components copied inline from solutions/Neukirch_ANT_IV_6_Ex20.lean;
original authors and attribution comments retained. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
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

end NT0318Inline17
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



end NT0319V2

set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
open NT0315ZHatClassification

namespace NT0318Positive
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

lemma model_nat_dense : DenseRange (fun n : ℕ => (n : ZHatModel)) := by
  let E : ZP Set.univ → ZHatModel := fun z p => z ⟨p, Set.mem_univ p⟩
  have hc : Continuous E := by
    apply continuous_pi
    intro p
    change Continuous (fun z : ZP Set.univ => z ⟨p, Set.mem_univ p⟩)
    exact continuous_apply (⟨p, Set.mem_univ p⟩ : (Set.univ : Set Nat.Primes))
  have hs : Function.Surjective E := fun z => ⟨fun p => z p.1, rfl⟩
  have hh : DenseRange (E ∘ (fun n : ℕ => (n : ZP Set.univ))) :=
    hs.denseRange.comp LeanNTBench.ClassField.zp_nat_diagonal_dense hc
  convert hh using 1

lemma closed_contains_multiples (B C : AddSubgroup ZHatModel)
    (hB : B.index ≠ 0) (hC : IsClosed (C : Set ZHatModel))
    (hc : (B.index : ZHatModel) ∈ C) : B ≤ C := by
  rw [subgroup_eq_mul_range B hB]
  rintro z ⟨w, rfl⟩
  have hpre : IsClosed {w : ZHatModel | B.index • w ∈ C} :=
    hC.preimage (continuous_nsmul B.index)
  have hn (n : ℕ) : B.index • (n : ZHatModel) ∈ C := by
    convert C.nsmul_mem hc n using 1 <;> simp only [nsmul_eq_mul]
    ring
  have hsub : closure (Set.range (fun n : ℕ => (n : ZHatModel))) ⊆
      {w : ZHatModel | B.index • w ∈ C} :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact hn n) hpre
  rw [model_nat_dense.closure_range] at hsub
  exact hsub (Set.mem_univ w)

lemma auxiliary_degree_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (σ : G) (hs : σ ∈ MulAction.stabilizer G (f.1 x))
    (hds : d σ = (absoluteDegree G d (f.1 x) : ZHatModel)) :
    ∃ (S : OpenSubgroup G) (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)),
      S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure ∧
      inertiaDeg G d (quotientPointMor G S S.isOpen (f.1 x) hS)
        (QuotientGroup.mk (1 : G)) = 1 := by
  let T := (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure
  have hopen : IsOpen (T : Set G) := NT0317Open.auxiliary_isOpen G d hd
    hd_cont hd_surj f x σ hs 1 (by decide) (by simpa using hds)
  let S : OpenSubgroup G := ⟨T, hopen⟩
  have hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x) := by
    apply Subgroup.topologicalClosure_minimal
    · exact sup_le (Subgroup.zpowers_le.mpr hs)
        (inf_le_right.trans (stabilizer_le_map G f x))
    · exact (⟨MulAction.stabilizer G (f.1 x), Y.cont (f.1 x)⟩ : OpenSubgroup G).isClosed
  refine ⟨S, hS, rfl, ?_⟩
  let q := quotientPointMor G S S.isOpen (f.1 x) hS
  let s : (quotObj G S S.isOpen).carrier := QuotientGroup.mk (1 : G)
  have hstab : MulAction.stabilizer G s = S.toSubgroup := by
    ext a
    change a • (QuotientGroup.mk (1 : G) : G ⧸ S.toSubgroup) =
      QuotientGroup.mk (1 : G) ↔ a ∈ S.toSubgroup
    simp [QuotientGroup.eq]
  have hmap : q.1 s = f.1 x := by simp [q, s, quotientPointMor, quotientPointMap_mk]
  have hC : IsClosed (dImg G d s : Set ZHatModel) := by
    rw [NT0319V2.point_dImg_eq_image G d hd, hstab]
    exact (S.isClosed.isCompact.image hd_cont).isClosed
  have hσS : σ ∈ S.toSubgroup :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))
  have hm : ((dImg G d (f.1 x)).index : ZHatModel) ∈ dImg G d s := by
    change ((dImg G d (f.1 x)).index : ZHatModel) ∈ (dImg G d s : Set ZHatModel)
    rw [NT0319V2.point_dImg_eq_image G d hd, hstab]
    exact ⟨σ, hσS, hds⟩
  have heq : dImg G d s = dImg G d (f.1 x) := by
    apply le_antisymm
    · apply AddSubgroup.closure_mono
      apply Set.image_mono
      rw [hstab]
      exact hS
    · exact closed_contains_multiples _ _
        (NT0319V2.point_dImg_index_ne_zero G d hd hd_surj (f.1 x)) hC hm
  change (dImg G d s).relIndex (dImg G d (q.1 s)) = 1
  rw [hmap, heq, AddSubgroup.relIndex_self]

end NT0318Positive

set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 ModulationReciprocity DegreeModulation CategoryTheory
open NT0315ZHatClassification

namespace NT0318Positive
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

lemma value_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (T : BSet G) (hT : IsConn G T) (m : ℤ) :
    ∃ a : A.obj T, ιZ T hT (v.app T a) = (m : ZHatModel) := by
  obtain ⟨V, hInt, _, _, hV⟩ := hv
  have hm := hInt m
  rw [← hV T hT] at hm
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hm
  exact ⟨a, ha⟩

lemma surjective_of_value_one
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18All G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (r : Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (a0 : Abelianization ↥(deck G f)) (b0 : A.obj Y)
    (hb0 : ιZ Y hf.2.1 (v.app Y b0) = 1)
    (hr0 : r a0 = Multiplicative.ofAdd (QuotientAddGroup.mk b0)) :
    Function.Surjective r := by
  classical
  obtain ⟨x⟩ := hf.1.1
  let y := f.1 x
  let n := Nat.card {a : X.carrier // f.1 a = y}
  have hn : 0 < n := by
    haveI : Nonempty {a : X.carrier // f.1 a = y} := ⟨⟨x, rfl⟩⟩
    exact Nat.card_pos
  obtain ⟨V, hInt, hDecomp, hDiv, hV⟩ := hv
  intro z
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective z.toAdd
  have hvalb : ιZ Y hf.2.1 (v.app Y b) ∈ V := by
    rw [← hV Y hf.2.1]
    exact ⟨_, ⟨b, rfl⟩, rfl⟩
  obtain ⟨m, w, hw, he⟩ := hDecomp n hn _ hvalb
  rw [← hV Y hf.2.1] at hw
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw
  have hc' : ιZ Y hf.2.1 (v.app Y c) = w := hc
  have hu : v.app Y (b - m • b0 - n • c) = 0 := by
    apply (ιZ Y hf.2.1).injective
    simp only [map_zero, map_sub, map_zsmul, map_nsmul, hb0, hc', he]
    simp [zsmul_eq_mul]
  obtain ⟨u, _, hu⟩ := (h18.2 X Y f hf).2.2.2 _ hu
  have hnc : n • c ∈ (A.push f).range := h18.1.2 X Y f hf y c
  have hdiff : b - m • b0 ∈ (A.push f).range := by
    have hh := (A.push f).range.add_mem (show b - m • b0 - n • c ∈ (A.push f).range from
      ⟨u, hu⟩) hnc
    convert hh using 1 <;> abel
  have hq : (QuotientAddGroup.mk b : A.obj Y ⧸ (A.push f).range) =
      m • QuotientAddGroup.mk b0 := by
    rw [← QuotientAddGroup.mk_zsmul]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr hdiff
  refine ⟨a0 ^ m, ?_⟩
  rw [map_zpow, hr0]
  apply Multiplicative.toAdd.injective
  change m • (QuotientAddGroup.mk b0 : A.obj Y ⧸ (A.push f).range) = z.toAdd
  exact hq.symm.trans hb

lemma reciprocity_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (T : BSet G), IsConn G T → Zmod.obj T ≃+ ZHatModel)
    (hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : IV_6_ex18.Hyp18All G d hd Zmod A v)
    {X Y : BSet G} (f : X ⟶ Y) (hf : IsGaloisMap G f)
    (r : Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : IsReciprocity G d hd Zmod ιZ A v f (r.comp Abelianization.of)) :
    Function.Surjective r := by
  obtain ⟨x⟩ := hf.1.1
  let B := dImg G d (f.1 x)
  have hm : (B.index : ZHatModel) ∈ (B : Set ZHatModel) := by
    simpa using B.nsmul_index_mem (1 : ZHatModel)
  rw [NT0319V2.point_dImg_eq_image G d hd] at hm
  obtain ⟨σ, hs, hds⟩ := hm
  have hfx : f.1 x = f.1 (σ • x) := by
    rw [f.2]
    exact (MulAction.mem_stabilizer_iff.mp hs).symm
  obtain ⟨e, he, hex⟩ := hf.2.2 x (σ • x) hfx
  let ε : ↥(deck G f) := ⟨e, he⟩
  obtain ⟨S, hS, hSeq, hi⟩ := auxiliary_degree_one d hd hd_cont hd_surj f x σ hs hds
  let T := quotObj G S S.isOpen
  let hT : IsConn G T := quotient_connected G S
  let q := quotientPointMor G S S.isOpen (f.1 x) hS
  obtain ⟨π, hπ⟩ := value_exists d hd Zmod ιZ hZ A v hv T hT 1
  have hπ' : ιZ T hT (v.app T π) = 1 := by simpa using hπ
  have hval : ιZ Y hf.2.1 (v.app Y (A.push q π)) = 1 := by
    have hnat := DFunLike.congr_fun (v.natural_push q) π
    change v.app Y (A.push q π) = Zmod.push q (v.app T π) at hnat
    rw [hnat]
    rw [(hZ T Y hT hf.2.1 q (QuotientGroup.mk (1 : G))).2, hi,
      one_nsmul, hπ']
  have hrval := hr x ε σ hs hex ⟨1, by decide, by simpa using hds⟩ S hS hSeq π hπ'
  exact surjective_of_value_one d hd Zmod ιZ hZ A v hv h18 f hf r
    (Abelianization.of ε) (A.push q π) hval hrval

end NT0318Positive

namespace NT0318RepairLevelIso
open LeanNTBench.ClassField.Sec6B IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)

/-- For the exact NT0318 family type, Hyp19All reduces bijectivity to
surjectivity. No abstract replacement isomorphism is introduced. -/
theorem bijective_of_hyp19All_of_surjective
    (h19 : IV_6_ex19.Hyp19All G A) (hf : IsGaloisMap G f)
    (r : Abelianization ↥(deck G f) →*
      Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hs : Function.Surjective r) : Function.Bijective r := by
  classical
  haveI : Finite ↥(deck G f) := Finite.of_injective
    (fun e : ↥(deck G f) => (e : Equiv.Perm X.carrier)) Subtype.coe_injective
  haveI : Finite (Abelianization ↥(deck G f)) := by
    apply Finite.of_surjective (Abelianization.of (G := ↥(deck G f)))
    exact QuotientGroup.mk'_surjective _
  have hcard : Nat.card (A.obj Y ⧸ (A.push f).range) =
      Nat.card (Abelianization ↥(deck G f)) := by
    rw [← AddSubgroup.index_eq_card]
    exact (h19 X Y f hf).1
  have hpos : Nat.card (A.obj Y ⧸ (A.push f).range) ≠ 0 := by
    rw [hcard]
    exact Nat.card_pos.ne'
  haveI : Finite (A.obj Y ⧸ (A.push f).range) := Nat.finite_of_card_ne_zero hpos
  haveI : Fintype (Abelianization ↥(deck G f)) := Fintype.ofFinite _
  haveI : Fintype (A.obj Y ⧸ (A.push f).range) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨hs, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard.symm⟩

theorem bijective_iff_surjective
    (h19 : IV_6_ex19.Hyp19All G A) (hf : IsGaloisMap G f)
    (r : Abelianization ↥(deck G f) →*
      Multiplicative (A.obj Y ⧸ (A.push f).range)) :
    Function.Bijective r ↔ Function.Surjective r :=
  ⟨fun h => h.2, bijective_of_hyp19All_of_surjective A f h19 hf r⟩

end NT0318RepairLevelIso

namespace Neukirch_ANT_IV_6_Ex19
namespace Sec6B.IV_6_ex19
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Neukirch IV.6 Exercise 19 (p. 309).
Under the cyclic class-field conditions, bijectivity of the canonical
abelianized reciprocity homomorphism at every prime-degree cover implies
bijectivity at every Galois cover. The given family is pinned by formula
(5.2), as constructed in Exercise 18; it is not an arbitrary abstract
isomorphism between the groups.  REPAIRED 2026-10-23 (user-approved direction
(a)): `Hyp18` strengthened to `Hyp18All` AND `Hyp19` to `Hyp19All` — at EVERY
Galois map (no cyclicity/unramifiedness restriction): unit descent injectivity,
deck-invariant units = pulled-back base units, unit push-kernel generated by
deck differences, unit norm surjectivity; and the all-Galois norm-index/kernel
clauses (the book's `#A(Y)/f_*A(X) = #G(X|Y)^ab`).  The pre-repair form was
refuted by a gate-verified counterexample
(metadata/NT-0318-counterexample.lean); audit: metadata/NT-0318-source-audit.md. -/
theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (h18 : LeanNTBench.ClassField.Sec6B.IV_6_ex18.Hyp18All G d hd Zmod A v)
    (h19 : LeanNTBench.ClassField.Sec6B.IV_6_ex19.Hyp19All G A)
    (r : ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f →
      Abelianization ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range))
    (hr : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      IsReciprocity G d hd Zmod ιZ A v f ((r X Y f hf).comp Abelianization.of))
    (hprime : ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f)
      (y : Y.carrier), Nat.Prime (Nat.card {a : X.carrier // f.1 a = y}) →
      Function.Bijective (r X Y f hf)) :
    ∀ (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f),
      Function.Bijective (r X Y f hf) := by
  intro X Y f hf
  exact NT0318RepairLevelIso.bijective_of_hyp19All_of_surjective A f h19 hf (r X Y f hf)
    (NT0318Positive.reciprocity_surjective d hd hd_cont hd_surj Zmod ιZ hZ A v hv h18
      f hf (r X Y f hf) (hr X Y f hf))

end Sec6B.IV_6_ex19
end Neukirch_ANT_IV_6_Ex19

#print axioms Neukirch_ANT_IV_6_Ex19.Sec6B.IV_6_ex19.statement
