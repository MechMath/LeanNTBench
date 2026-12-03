/- @problem
id:          NT-0301
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 5.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_5_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/311
upstream:
reviewed_by:
defects:
-/
/-
NT-0301: Neukirch, Algebraic Number Theory, IV.5 Exercise 2.
Standalone proof assembled 2026-10-21 from the existing NT0301 collaborative
formalization and the undivided finite Frobenius power-tower descent below.
Original attribution notices are preserved in the inlined sources.
-/
import Mathlib
import Common.ClassField.BasePValuation

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/- Standalone component: NT0301VerifiedBase20261021c. -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/- Inlined from Common/LocalClassField/QuotientTower.lean. -/
section
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


set_option autoImplicit false

/-!
# Quotients in subgroup towers

This file supplies the type-level equivalences between the quotient of a
subgroup and the corresponding quotient after viewing that subgroup inside a
larger group. They complement Mathlib's natural-number relative-index laws
when cardinal-valued indices must also cover infinite towers.
-/

noncomputable section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

/-- Viewing `H` inside `K` does not change the quotient of `H` by the
subgroup induced by `M`. -/
def quotientSubgroupOfEquiv {H K M : Subgroup G} (hHK : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := Quotient.map' (subgroupOfEquivOfLe hHK) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  invFun := Quotient.map' (subgroupOfEquivOfLe hHK).symm (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).apply_symm_apply x)

/-- A quotient by the bottom of a subgroup tower is equivalent to the product
of the two successive quotient types. -/
def quotientTowerEquiv {M L K : Subgroup G} (hML : M ≤ L) (hLK : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K hML)).trans
    (Equiv.prodCongr (Equiv.refl _) (quotientSubgroupOfEquiv hLK))

end Subgroup

end
end

/- Inlined from .workspace/tmp/NT0301ActualNormTowerBridge.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/- Adapted from the generic coset norm tower proof in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`. -/
private theorem cosetAction_towerProductEquiv
    (H L M : Subgroup G) (hML : M ≤ L) (hLH : L ≤ H)
    [Finite (H ⧸ L.subgroupOf H)] [Finite (L ⧸ M.subgroupOf L)]
    (a : fixedSubgroup G A M)
    (q : H ⧸ L.subgroupOf H) (r : L ⧸ M.subgroupOf L) :
    cosetAction G A H M (hML.trans hLH) a
        ((Subgroup.quotientTowerEquiv hML hLH).symm (q, r)) =
      (Quotient.out q : H).1 • cosetAction G A L M hML a r := by
  induction r using QuotientGroup.induction_on with
  | _ x =>
    have he : (Subgroup.quotientTowerEquiv hML hLH).symm
        (q, QuotientGroup.mk x) =
        QuotientGroup.mk (Quotient.out q * Subgroup.inclusion hLH x) := rfl
    rw [he, cosetAction_mk, cosetAction_mk]
    change ((Quotient.out q : H).1 * x.1) • a.1 =
      (Quotient.out q : H).1 • x.1 • a.1
    rw [mul_smul]

theorem actual_openNorm_trans_apply (M L H : OpenSubgroup G)
    (hML : M ≤ L) (hLH : L ≤ H) (a : Fixed (A := A) M) :
    openNorm L H hLH (openNorm M L hML a) =
      openNorm M H (hML.trans hLH) a := by
  apply Subtype.ext
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  letI : Finite (L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' L.toSubgroup _ L.isOpen
      (M.isOpen.preimage continuous_subtype_val)
  letI : Finite (H.toSubgroup ⧸ M.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (M.isOpen.preimage continuous_subtype_val)
  let fHL : Fintype (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Fintype.ofFinite _
  let fLM : Fintype (L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup) :=
    Fintype.ofFinite _
  let fHM : Fintype (H.toSubgroup ⧸ M.toSubgroup.subgroupOf H.toSubgroup) :=
    Fintype.ofEquiv
      ((H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ×
        (L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup))
      (Subgroup.quotientTowerEquiv hML hLH).symm
  have hfHL : Fintype.ofFinite
      (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) = fHL :=
    Subsingleton.elim _ _
  have hfLM : Fintype.ofFinite
      (L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup) = fLM :=
    Subsingleton.elim _ _
  have hfHM : Fintype.ofFinite
      (H.toSubgroup ⧸ M.toSubgroup.subgroupOf H.toSubgroup) = fHM :=
    Subsingleton.elim _ _
  change normValue G A H.toSubgroup L.toSubgroup hLH
      (openNorm M L hML a) =
    normValue G A H.toSubgroup M.toSubgroup (hML.trans hLH) a
  unfold normValue
  rw [hfHL, hfHM]
  have houter : ∀ q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup,
      cosetAction G A H.toSubgroup L.toSubgroup hLH
        (openNorm M L hML a) q =
        (Quotient.out q : H).1 • normValue G A L.toSubgroup M.toSubgroup hML a := by
    intro q
    conv_lhs => rw [← Quotient.out_eq' q]
    rw [cosetAction_mk]
    rfl
  simp_rw [houter]
  simp only [normValue]
  rw [hfLM]
  simp_rw [Finset.smul_prod']
  calc
    (∏ q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup,
        ∏ r : L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup,
          (Quotient.out q : H).1 • cosetAction G A L.toSubgroup M.toSubgroup hML a r) =
      ∏ q : (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ×
          (L.toSubgroup ⧸ M.toSubgroup.subgroupOf L.toSubgroup),
        cosetAction G A H.toSubgroup M.toSubgroup (hML.trans hLH) a
          ((Subgroup.quotientTowerEquiv hML hLH).symm q) := by
          rw [Fintype.prod_prod_type]
          apply Fintype.prod_congr
          intro q
          apply Fintype.prod_congr
          intro r
          exact (cosetAction_towerProductEquiv H.toSubgroup L.toSubgroup
            M.toSubgroup hML hLH a q r).symm
    _ = ∏ q, cosetAction G A H.toSubgroup M.toSubgroup (hML.trans hLH) a q := by
      exact (Subgroup.quotientTowerEquiv hML hLH).symm.prod_comp _

theorem actual_normalizedHom_openNorm_pow
    (v : BasePValuation (A := A) P d) (hd : Function.Surjective d)
    (S H : OpenSubgroup G) (hSH : S ≤ H) (a : Fixed (A := A) S) :
    (v.normalizedHom hd H (openNorm S H hSH a)) ^ residueDegree d H =
      (v.normalizedHom hd S a) ^ residueDegree d S := by
  calc
    _ = v.valuation (openNorm H ⊤ le_top (openNorm S H hSH a)) :=
      v.normalizedValue_spec H _
    _ = v.valuation (openNorm S ⊤ le_top a) := by
      rw [actual_openNorm_trans_apply S H ⊤ hSH le_top a]
    _ = _ := (v.normalizedValue_spec S a).symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormFixedPower.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]

theorem actual_openNorm_fixed_power
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (a : Fixed (A := A) H) :
    openNorm L H hLH
      ⟨a.1, fun l => a.2 ⟨l.1, hLH l.2⟩⟩ =
        a ^ (L.toSubgroup.subgroupOf H.toSubgroup).index := by
  apply Subtype.ext
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (H.toSubgroup ⧸
    L.toSubgroup.subgroupOf H.toSubgroup)
  change normValue G A H.toSubgroup L.toSubgroup hLH
    ⟨a.1, fun l => a.2 ⟨l.1, hLH l.2⟩⟩ = _
  unfold normValue
  have hterm : ∀ q : H.toSubgroup ⧸
      L.toSubgroup.subgroupOf H.toSubgroup,
      cosetAction G A H.toSubgroup L.toSubgroup hLH
        (⟨a.1, fun l => a.2 ⟨l.1, hLH l.2⟩⟩ : Fixed (A := A) L) q = a.1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ x => exact a.2 x
  simp_rw [hterm]
  rw [Finset.prod_const]
  change a.1 ^ Fintype.card
    (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
      a.1 ^ (L.toSubgroup.subgroupOf H.toSubgroup).index
  rw [Subgroup.index_eq_card]
  rw [Nat.card_eq_fintype_card]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ProPFrobeniusFixedFieldGroupConstruction.lean. -/
section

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

open LeanNTBench.ClassField

/-- Every finite quotient of the selected prime product is cyclic, generated
by the diagonal degree one. This also covers an empty set of primes. -/
theorem zp_finiteQuotient_diagonal_generates (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] :
    Subgroup.zpowers
      (QuotientGroup.mk ((zpIntegralTarget P).positive 1) :
        (Multiplicative (ZP P)) ⧸ J) = ⊤ := by
  apply eq_top_iff.mpr
  intro q _
  refine Quotient.inductionOn' q ?_
  intro z
  have hJ : J.index ≠ 0 := J.index_ne_zero_of_finite
  have hOpenJ : IsOpen (J : Set (Multiplicative (ZP P))) :=
    zp_finiteIndexSubgroup_isOpen P J hJ
  have hOpenCoset : IsOpen {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J} :=
    hOpenJ.preimage (continuous_const.mul continuous_id)
  have hNonempty : {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J}.Nonempty :=
    ⟨z, by simp⟩
  have hDense : DenseRange (fun n : ℕ => (zpIntegralTarget P).positive n) := by
    have h := zp_nat_diagonal_dense P
    have hOfAdd : DenseRange (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) :=
      (show Function.Surjective (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) from
        fun x => ⟨x.toAdd, rfl⟩).denseRange
    exact hOfAdd.comp h continuous_ofAdd
  obtain ⟨_, hzn, n, rfl⟩ :=
    (dense_iff_inter_open.mp hDense) _ hOpenCoset hNonempty
  have hq : (QuotientGroup.mk z : (Multiplicative (ZP P)) ⧸ J) =
      QuotientGroup.mk ((zpIntegralTarget P).positive n) := by
    apply QuotientGroup.eq.mpr
    exact hzn
  change (QuotientGroup.mk z : (Multiplicative (ZP P)) ⧸ J) ∈ _
  rw [hq]
  rw [show (zpIntegralTarget P).positive n =
      ((zpIntegralTarget P).positive 1) ^ n by
        rw [zp_positive_eq_pow_one]
        simp [zp_positive_eq_pow_one]]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) n

/-- Every finite quotient of the selected prime product is cyclic. -/
theorem zp_finiteQuotient_cyclic (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] :
    IsCyclic ((Multiplicative (ZP P)) ⧸ J) :=
  isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨_, zp_finiteQuotient_diagonal_generates P J⟩

/-- The diagonal degree one has order equal to the finite quotient index. -/
theorem zp_finiteQuotient_diagonal_order (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] :
    orderOf (QuotientGroup.mk ((zpIntegralTarget P).positive 1) :
      (Multiplicative (ZP P)) ⧸ J) = J.index := by
  have hgen := zp_finiteQuotient_diagonal_generates P J
  rw [orderOf_eq_card_of_zpowers_eq_top hgen]
  exact (Subgroup.index_eq_card J).symm

/-- The canonical finite cyclic quotient, with its diagonal degree-one
generator identified with `1` in `ZMod`. -/
noncomputable def zp_finiteQuotient_zmodEquiv (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] :
    Multiplicative (ZMod J.index) ≃* ((Multiplicative (ZP P)) ⧸ J) := by
  let g : (Multiplicative (ZP P)) ⧸ J :=
    QuotientGroup.mk ((zpIntegralTarget P).positive 1)
  have hg : ∀ x, x ∈ Subgroup.zpowers g := by
    intro x
    have h := zp_finiteQuotient_diagonal_generates P J
    rw [h]
    trivial
  have hn : Nat.card ((Multiplicative (ZP P)) ⧸ J) = J.index := by
    exact (Subgroup.index_eq_card J).symm
  exact zmodMulEquivOfGenerator hg hn

@[simp] theorem zp_finiteQuotient_zmodEquiv_one (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] :
    zp_finiteQuotient_zmodEquiv P J (Multiplicative.ofAdd (1 : ZMod J.index)) =
      QuotientGroup.mk ((zpIntegralTarget P).positive 1) := by
  exact zmodMulEquivOfGenerator_apply_ofAdd_one _ _

@[simp] theorem zp_finiteQuotient_zmodEquiv_int (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) [J.Normal]
    [Finite ((Multiplicative (ZP P)) ⧸ J)] (m : ℤ) :
    zp_finiteQuotient_zmodEquiv P J
        (Multiplicative.ofAdd (m : ZMod J.index)) =
      QuotientGroup.mk (Multiplicative.ofAdd (m : ZP P)) := by
  rw [zp_finiteQuotient_zmodEquiv,
    zmodMulEquivOfGenerator_apply_ofAdd_intCast]
  apply QuotientGroup.eq.mpr
  have hEq : (Multiplicative.ofAdd ((1 : ℕ) : ZP P)) ^ m =
      Multiplicative.ofAdd (m : ZP P) := by
    apply Multiplicative.ext
    ext p
    simp
  have hOne : (zpIntegralTarget P).positive 1 =
      Multiplicative.ofAdd ((1 : ℕ) : ZP P) := rfl
  change ((zpIntegralTarget P).positive 1 ^ m)⁻¹ *
    Multiplicative.ofAdd (m : ZP P) ∈ J
  rw [hOne, hEq, inv_mul_cancel]
  exact J.one_mem

universe u

/-- Every open level admits a lift of the arithmetic Frobenius with
normalized degree one and original degree equal to its residue degree. -/
theorem DegreeData.exists_arithmeticFrobenius
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (D : DegreeData G (ZP P))
    (H : OpenSubgroup G) :
    ∃ st : H.toSubgroup,
      D.normalizedDegree H st = (zpIntegralTarget P).positive 1 ∧
      D.degree st.1 =
        (zpIntegralTarget P).positive (D.residueDegree H.toSubgroup) := by
  obtain ⟨st, hst⟩ :=
    D.normalizedDegree_surjective H ((zpIntegralTarget P).positive 1)
  refine ⟨st, hst, ?_⟩
  apply Multiplicative.ext
  have h := D.residueDegree_nsmul_normalizedDegree H st
  rw [hst] at h
  change (D.degree st.1).toAdd =
    ((zpIntegralTarget P).positive (D.residueDegree H.toSubgroup)).toAdd
  rw [← h]
  ext p
  simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-- Residue degrees multiply in a tower of open subgroups. -/
theorem DegreeData.residueDegree_tower
    {G : Type u} [Group G] [TopologicalSpace G]
    {P : Set Nat.Primes} (D : DegreeData G (ZP P))
    (L H : OpenSubgroup G) (hLH : L ≤ H) :
    (D.subgroupImage L.toSubgroup).relIndex
        (D.subgroupImage H.toSubgroup) *
      D.residueDegree H.toSubgroup =
      D.residueDegree L.toSubgroup := by
  exact Subgroup.relIndex_mul_index
    (Subgroup.map_mono hLH)

/-- Normalized degrees in a tower differ by the relative residue index. -/
theorem DegreeData.normalizedDegree_tower
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (D : DegreeData G (ZP P))
    (L H : OpenSubgroup G) (hLH : L ≤ H) (k : L.toSubgroup) :
    ((D.subgroupImage L.toSubgroup).relIndex
        (D.subgroupImage H.toSubgroup)) •
      (D.normalizedDegree L k).toAdd =
    (D.normalizedDegree H ⟨k.1, hLH k.2⟩).toAdd := by
  apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
  change D.residueDegree H.toSubgroup •
      ((D.subgroupImage L.toSubgroup).relIndex
        (D.subgroupImage H.toSubgroup) •
        (D.normalizedDegree L k).toAdd) =
    D.residueDegree H.toSubgroup •
      (D.normalizedDegree H ⟨k.1, hLH k.2⟩).toAdd
  rw [← mul_nsmul, D.residueDegree_tower L H hLH]
  rw [D.residueDegree_nsmul_normalizedDegree L]
  exact (D.residueDegree_nsmul_normalizedDegree H
    ⟨k.1, hLH k.2⟩).symm

/-! ## The finite residue model attached to an open field -/

namespace DegreeData

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {P : Set Nat.Primes} (D : DegreeData G (ZP P))

/-- The finite cyclic residue group of an open field.  Its quotient is taken
from the actual degree image, rather than a chosen abstract group of the same
cardinality. -/
def finiteResidueGroup (H : OpenSubgroup G) : Type :=
  Multiplicative (ZP P) ⧸ D.subgroupImage H.toSubgroup

instance finiteResidueGroup_normal (H : OpenSubgroup G) :
    (D.subgroupImage H.toSubgroup).Normal := inferInstance

instance finiteResidueGroup_finite (H : OpenSubgroup G) :
    Finite (Multiplicative (ZP P) ⧸ D.subgroupImage H.toSubgroup) :=
  (D.subgroupImage H.toSubgroup).index_ne_zero_iff_finite.mp
    (D.residueDegree_open_ne_zero H)

/-- The canonical cyclic coordinate on the finite residue group. -/
noncomputable def finiteResidueZModEquiv (H : OpenSubgroup G) :
    Multiplicative (ZMod (D.residueDegree H.toSubgroup)) ≃*
      (Multiplicative (ZP P) ⧸ D.subgroupImage H.toSubgroup) :=
  letI := D.finiteResidueGroup_finite H
  zp_finiteQuotient_zmodEquiv P (D.subgroupImage H.toSubgroup)

@[simp] theorem finiteResidueZModEquiv_one (H : OpenSubgroup G) :
    D.finiteResidueZModEquiv H (Multiplicative.ofAdd (1 :
      ZMod (D.residueDegree H.toSubgroup))) =
        (QuotientGroup.mk ((zpIntegralTarget P).positive 1) :
          D.finiteResidueGroup H) :=
  by
    letI := D.finiteResidueGroup_finite H
    exact zp_finiteQuotient_zmodEquiv_one P (D.subgroupImage H.toSubgroup)

@[simp] theorem finiteResidueZModEquiv_int (H : OpenSubgroup G) (m : ℤ) :
    D.finiteResidueZModEquiv H (Multiplicative.ofAdd (m :
      ZMod (D.residueDegree H.toSubgroup))) =
        (QuotientGroup.mk (Multiplicative.ofAdd (m : ZP P)) :
          D.finiteResidueGroup H) :=
  by
    letI := D.finiteResidueGroup_finite H
    exact zp_finiteQuotient_zmodEquiv_int P (D.subgroupImage H.toSubgroup) m

/-- The Frobenius datum in the finite residue model is constructed from the
actual degree map, including the lift to the given open subgroup. -/
structure FiniteResidueFrobenius (H : OpenSubgroup G) where
  lift : H.toSubgroup
  normalized_degree : D.normalizedDegree H lift =
    (zpIntegralTarget P).positive 1
  raw_degree : D.degree lift.1 =
    (zpIntegralTarget P).positive (D.residueDegree H.toSubgroup)

noncomputable def finiteResidueFrobenius (H : OpenSubgroup G) :
    D.FiniteResidueFrobenius H := by
  let s := Classical.choose (D.exists_arithmeticFrobenius H)
  exact ⟨s, (Classical.choose_spec (D.exists_arithmeticFrobenius H)).1,
    (Classical.choose_spec (D.exists_arithmeticFrobenius H)).2⟩

/-- The residue Frobenius generates the finite residue quotient. -/
theorem finiteResidue_generator (H : OpenSubgroup G) :
    Subgroup.zpowers
      (QuotientGroup.mk ((zpIntegralTarget P).positive 1) :
        D.finiteResidueGroup H) = ⊤ :=
  by
    letI := D.finiteResidueGroup_finite H
    exact zp_finiteQuotient_diagonal_generates P (D.subgroupImage H.toSubgroup)

end DegreeData

/-! ## The finite class-field input, built from the source valuation -/

namespace FiniteModel

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- The concrete data of a finite Galois cover.  The valuation and norm are
the maps supplied or constructed by the benchmark's source hypotheses. -/
structure FiniteClassFieldInput (hd : Function.Surjective d)
    (v : BasePValuation (A := A) P d) where
  upper : OpenSubgroup G
  lower : OpenSubgroup G
  lower_le_upper : lower ≤ upper
  lower_normal : ∀ g ∈ upper, ∀ x ∈ lower,
    g * x * g⁻¹ ∈ lower

namespace FiniteClassFieldInput

variable {hd : Function.Surjective d}
  {v : BasePValuation (A := A) P d}
  (F : FiniteClassFieldInput hd v)

/-- The actual finite coset-product norm of the cover. -/
noncomputable def norm : Fixed (A := A) F.lower →* Fixed (A := A) F.upper :=
  openNorm F.lower F.upper F.lower_le_upper

/-- Relative valuations are derived by normalizing the base valuation of
the norm, as in the source's `BasePValuation.toPValuation`. -/
noncomputable def upperValuation : Fixed (A := A) F.upper →* Multiplicative (ZP P) :=
  (v.toPValuation hd).valuation F.upper

noncomputable def lowerValuation : Fixed (A := A) F.lower →* Multiplicative (ZP P) :=
  (v.toPValuation hd).valuation F.lower

theorem upperValuation_normalized (a : Fixed (A := A) F.upper) :
    (F.upperValuation a) ^ residueDegree d F.upper =
      v.valuation (openNorm F.upper ⊤ le_top a) :=
  by simpa only [upperValuation, BasePValuation.toPValuation,
      BasePValuation.normalizedHom_top] using
    (v.toPValuation hd).normalized F.upper a

theorem lowerValuation_normalized (a : Fixed (A := A) F.lower) :
    (F.lowerValuation a) ^ residueDegree d F.lower =
      v.valuation (openNorm F.lower ⊤ le_top a) :=
  by simpa only [lowerValuation, BasePValuation.toPValuation,
      BasePValuation.normalizedHom_top] using
    (v.toPValuation hd).normalized F.lower a

/-- The target of finite reciprocity, formed from the actual finite norm. -/
def normClass : Type _ :=
  (↥(Fixed (A := A) F.upper)) ⧸ F.norm.range

noncomputable instance normClass_commGroup : CommGroup F.normClass :=
  QuotientGroup.Quotient.commGroup F.norm.range

/-- The exact norm class of a fixed element. -/
noncomputable def classOf (a : Fixed (A := A) F.upper) : F.normClass :=
  QuotientGroup.mk a

@[simp] theorem classOf_norm (a : Fixed (A := A) F.lower) :
    F.classOf (F.norm a) = 1 := by
  exact (QuotientGroup.eq_one_iff (F.norm a)).mpr ⟨a, rfl⟩

/-- The source's unramified unit-cohomology hypothesis supplies both finite
unit norm surjectivity and the cyclic coboundary description, on the actual
finite cover in this model. -/
theorem unramified_unit_cohomology
    (hcohomology : UnitCohomologyVanishes d (v.toPValuation hd))
    (hunramified : F.upper.toSubgroup ⊓ d.ker ≤ F.lower.toSubgroup)
    (st : F.upper)
    (hst : d st = Multiplicative.ofAdd (residueDegree d F.upper : ZP P)) :
    (∀ u : Fixed (A := A) F.upper, F.upperValuation u = 1 →
      ∃ w : Fixed (A := A) F.lower,
        F.lowerValuation w = 1 ∧ F.norm w = u) ∧
    (∀ w : Fixed (A := A) F.lower, F.lowerValuation w = 1 →
      F.norm w = 1 →
      ∃ a : Fixed (A := A) F.lower, F.lowerValuation a = 1 ∧
        (w : A) = (st : G) • (a : A) * (a : A)⁻¹) := by
  simpa only [upperValuation, lowerValuation, norm] using
    hcohomology F.upper F.lower F.lower_le_upper F.lower_normal
      hunramified st hst

end FiniteClassFieldInput

end FiniteModel

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

theorem zp_diagonal_multiples_closure (P : Set Nat.Primes) (n : ℕ) :
    closure (Set.range (fun k : ℕ => (n * k : ZP P))) =
      Set.range (fun z : ZP P => n • z) := by
  let f : ZP P → ZP P := fun z => n • z
  have hf : Continuous f := continuous_nsmul n
  have hclosed : IsClosedMap f := hf.isClosedMap
  calc
    closure (Set.range (fun k : ℕ => (n * k : ZP P))) =
        closure (f '' Set.range (fun k : ℕ => (k : ZP P))) := by
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨(k : ZP P), ⟨k, rfl⟩, by simp [f, nsmul_eq_mul]⟩
          · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, by simp [f, nsmul_eq_mul]⟩
    _ = f '' closure (Set.range (fun k : ℕ => (k : ZP P))) :=
      hclosed.closure_image_eq_of_continuous hf _
    _ = Set.range f := by rw [(zp_nat_diagonal_dense P).closure_range]; simp

theorem zp_degree_isOpenMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IsOpenMap d :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (IsQuotientMap.of_surjective_continuous hd_surj hd_cont)).isOpenMap

private theorem zpowers_kernel_closure_contains_degree_preimage
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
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
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ M)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    IsOpen (closure ((Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G)) := by
  let K : Subgroup G :=
    (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).topologicalClosure
  let t : G := s ^ q
  have hdt : d t = Multiplicative.ofAdd (q * n : ZP P) := by
    dsimp [t]
    rw [map_pow, hds]
    change Multiplicative.ofAdd (q • (n : ZP P)) =
      Multiplicative.ofAdd (q * n : ZP P)
    simp [nsmul_eq_mul]
  have hqn : q * n ≠ 0 := mul_ne_zero hq hn
  have hrange : Set.range
      (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z)) ⊆
      closure (Set.range (fun k : ℤ => d (t ^ k))) := by
    have hsmall : Set.range
        (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP P)) ⊆
        Set.range (fun k : ℤ => d (t ^ k)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      change d (t ^ (k : ℤ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP P)
      rw [zpow_natCast, map_pow, hdt]
      change Multiplicative.ofAdd (k • (q * n : ZP P)) =
        Multiplicative.ofAdd ((q * n) * k : ZP P)
      simp [nsmul_eq_mul, mul_comm]
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : Multiplicative.ofAdd ((q * n) • z) ∈
        closure (Set.range
          (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP P))) := by
      change (q * n) • z ∈ closure
        (Set.range (fun k : ℕ => ((q * n) * k : ZP P)))
      convert (show (q * n) • z ∈
        Set.range (fun w : ZP P => (q * n) • w) from ⟨z, rfl⟩) using 1
      simpa only [Nat.cast_mul, mul_assoc] using
        zp_diagonal_multiples_closure P (q * n)
    exact closure_mono hsmall hz
  have hpre0 : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z))) ⊆
      closure ((Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
    intro g hg
    exact zpowers_kernel_closure_contains_degree_preimage d hd_cont hd_surj M t
      (by simpa [t] using hsq) ⟨hg.1, hrange hg.2⟩
  have hauxle : Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) ≤
      Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      exact (le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker))
        (Subgroup.pow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) q)
    · exact le_sup_right
  have hpre : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z))) ⊆ (K : Set G) := by
    exact hpre0.trans (closure_mono hauxle)
  have hopenpre : IsOpen ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z))) := by
    have hopen : IsOpen (Set.range
        (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z))) :=
      zp_nsmul_range_isOpen P (q * n) hqn
    exact M.isOpen.inter (hopen.preimage hd_cont)
  have hone : (1 : G) ∈ ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP P => Multiplicative.ofAdd ((q * n) • z))) := by
    refine ⟨M.one_mem, ⟨0, ?_⟩⟩
    simp
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_of_mem_nhds K
      (Filter.mem_of_superset (hopenpre.mem_nhds hone) hpre)
  simpa [K, Subgroup.topologicalClosure_coe] using hKopen

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

/-- The closed subgroup generated by an arithmetic element and the inertia
of a lower open field is itself open. -/
noncomputable def frobeniusFixedOpenSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0)
    (hsq : s ^ q ∈ M) (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) : OpenSubgroup G where
  toSubgroup :=
    (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).topologicalClosure
  isOpen' := by
    simpa [Subgroup.topologicalClosure_coe] using
      zpowers_unramified_closure_isOpen d hd_cont hd_surj M s q hq hsq n hn hds

/-- The fixed-field group contains its chosen Frobenius lift. -/
theorem mem_frobeniusFixedOpenSubgroup_generator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0)
    (hsq : s ^ q ∈ M) (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    s ∈ frobeniusFixedOpenSubgroup d hd_cont hd_surj M s q hq hsq n hn hds := by
  change s ∈ (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).topologicalClosure
  apply (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).le_topologicalClosure
  exact (le_sup_left : Subgroup.zpowers s ≤
    Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)) (Subgroup.mem_zpowers s)

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField

/-- The fixed-field group contains the inertia of the lower field. -/
theorem lowerInertia_le_frobeniusFixedOpenSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0)
    (hsq : s ^ q ∈ M) (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    M.toSubgroup ⊓ d.ker ≤
      (frobeniusFixedOpenSubgroup d hd_cont hd_surj M s q hq hsq n hn hds).toSubgroup := by
  intro x hx
  change x ∈ (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).topologicalClosure
  apply (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).le_topologicalClosure
  exact (le_sup_right : M.toSubgroup ⊓ d.ker ≤
    Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)) hx

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField

/-- The group generated by a Frobenius element over a lower level stays
inside its upper open field. -/
theorem frobeniusFixedOpenSubgroup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M H : OpenSubgroup G) (hMH : M ≤ H) (s : G) (hs : s ∈ H)
    (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ M)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    frobeniusFixedOpenSubgroup d hd_cont hd_surj M s q hq hsq n hn hds ≤ H := by
  intro x hx
  change x ∈ (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).topologicalClosure at hx
  have hgen : Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) ≤ H.toSubgroup := by
    apply sup_le
    · exact Subgroup.zpowers_le.mpr hs
    · exact (inf_le_left : M.toSubgroup ⊓ d.ker ≤ M.toSubgroup).trans hMH
  exact (Subgroup.topologicalClosure_minimal _ hgen H.isClosed) hx

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301FrobeniusInertiaEquality.lean. -/
section

set_option autoImplicit false

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

/-- A supported modulus detects integral divisibility in the selected
prime-adic coordinates. -/
private theorem zp_int_mem_multiple_iff_dvd
    (P : Set Nat.Primes) (q : ℕ) (hq : q ≠ 0)
    (hsupport : HasPrimeSupport P q) (z : ℤ)
    (hz : (z : ZP P) ∈ Set.range (fun w : ZP P => q • w)) :
    (q : ℤ) ∣ z := by
  obtain ⟨w, hw⟩ := hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hqfactor : q.factorization ≤ z.natAbs.factorization := by
    apply Finsupp.le_def.mpr
    intro p
    by_cases hp : p.Prime
    · by_cases hpq : p ∣ q
      · obtain ⟨r, hrP, hr⟩ := hsupport p hp hpq
        subst p
        have hpowq : (r : ℕ) ^ q.factorization (r : ℕ) ∣ q := Nat.ordProj_dvd q r
        have hcoord : (z : ℤ_[r.1]) = (q : ℤ_[r.1]) * w ⟨r, hrP⟩ := by
          have h := congrFun hw ⟨r, hrP⟩
          simpa [nsmul_eq_mul] using h.symm
        have hpowcast : (r.1 : ℤ_[r.1]) ^ q.factorization r.1 ∣ (z : ℤ_[r.1]) := by
          have hpowintq : ((r.1 : ℕ) ^ q.factorization r.1 : ℤ) ∣ (q : ℤ) :=
            by exact_mod_cast hpowq
          have hpowpadicq : ((r.1 : ℕ) ^ q.factorization r.1 : ℤ_[r.1]) ∣
              (q : ℤ_[r.1]) :=
            by simpa using map_dvd (Int.castRingHom ℤ_[r.1]) hpowintq
          rw [hcoord]
          simpa only [Nat.cast_pow] using dvd_mul_of_dvd_left hpowpadicq _
        have hpowint : (r.1 : ℤ) ^ q.factorization r.1 ∣ z := by
          exact (PadicInt.pow_p_dvd_int_iff _ _).mp (by simpa using hpowcast)
        have hpownat : r.1 ^ q.factorization r.1 ∣ z.natAbs := by
          exact (Int.natCast_dvd).mp (by simpa using hpowint)
        exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz0)).mp hpownat
      · simp [Nat.factorization_eq_zero_of_not_dvd hpq]
    · simp [Nat.factorization_eq_zero_of_not_prime q hp]
  have hdiv : q ∣ z.natAbs :=
    (Nat.factorization_le_iff_dvd hq (Int.natAbs_ne_zero.mpr hz0)).mp hqfactor
  exact (Int.natCast_dvd).mpr hdiv

/-- The benchmark's support assumption for normal open subgroups controls
the index of every open subgroup and every relative open index. -/
theorem openSubgroup_index_hasPrimeSupport
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (P : Set Nat.Primes)
    (hglobal : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      HasPrimeSupport P N.toSubgroup.index)
    (L : OpenSubgroup G) : HasPrimeSupport P L.toSubgroup.index := by
  letI : Finite (G ⧸ L.toSubgroup) :=
    L.toSubgroup.quotient_finite_of_isOpen L.isOpen
  letI : L.toSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let K : OpenSubgroup G := {
    toSubgroup := L.toSubgroup.normalCore
    isOpen' := L.toSubgroup.normalCore.isOpen_of_isClosed_of_finiteIndex
      (L.toSubgroup.normalCore_isClosed
        (L.toSubgroup.isClosed_of_isOpen L.isOpen)) }
  have hKNormal : K.toSubgroup.Normal := by
    change L.toSubgroup.normalCore.Normal
    infer_instance
  have hKsupport := hglobal K hKNormal
  intro p hp hpdvd
  apply hKsupport p hp
  exact hpdvd.trans (Subgroup.index_dvd_of_le L.toSubgroup.normalCore_le)

theorem relativeOpenSubgroup_index_hasPrimeSupport
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (P : Set Nat.Primes)
    (hglobal : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      HasPrimeSupport P N.toSubgroup.index)
    (H L : OpenSubgroup G) (hLH : L ≤ H) :
    HasPrimeSupport P (L.toSubgroup.subgroupOf H.toSubgroup).index := by
  have hsupport := openSubgroup_index_hasPrimeSupport P hglobal L
  intro p hp hpdvd
  apply hsupport p hp
  have hindex := Subgroup.relIndex_mul_index hLH
  change (L.toSubgroup.subgroupOf H.toSubgroup).index * H.toSubgroup.index =
    L.toSubgroup.index at hindex
  exact hpdvd.trans ⟨H.toSubgroup.index, hindex.symm⟩

/-- A positive-degree cyclic lift adds no new inertia when its finite
period has only selected prime divisors. -/
theorem frobeniusFixedOpenSubgroup_inf_ker
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0)
    (hsq : s ^ q ∈ M) (hsnorm : s ∈ Subgroup.normalizer M.toSubgroup)
    (hproP : HasPrimeSupport P q) (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    (frobeniusFixedOpenSubgroup d hd_cont hd_surj M s q hq hsq n hn hds).toSubgroup ⊓
        d.ker = M.toSubgroup ⊓ d.ker := by
  let N : Subgroup G := M.toSubgroup ⊓ d.ker
  have hkerNormal : d.ker.Normal := inferInstance
  have hsN : s ∈ Subgroup.normalizer N := by
    apply (Subgroup.mem_normalizer_iff (H := N)).mpr
    intro x
    constructor
    · intro hx
      refine ⟨(Subgroup.mem_normalizer_iff.mp hsnorm x).mp hx.1, ?_⟩
      exact hkerNormal.conj_mem x hx.2 s
    · intro hx
      have hsi : s⁻¹ ∈ Subgroup.normalizer M.toSubgroup := Subgroup.inv_mem _ hsnorm
      have hm := (Subgroup.mem_normalizer_iff.mp hsi (s * x * s⁻¹)).mp hx.1
      have hk := hkerNormal.conj_mem (s * x * s⁻¹) hx.2 s⁻¹
      constructor
      · simpa [mul_assoc] using hm
      · simpa [mul_assoc] using hk
  have hzpN : Subgroup.zpowers s ≤ Subgroup.normalizer N := Subgroup.zpowers_le.mpr hsN
  let T : Subgroup G := Subgroup.zpowers s ⊔ N
  let U : Set G := d ⁻¹' Set.range (fun z : ZP P =>
      Multiplicative.ofAdd ((q * n) • z))
  have hUopen : IsOpen U := by
    apply (zp_nsmul_range_isOpen P (q * n) (mul_ne_zero hq hn)).preimage
    exact hd_cont
  have hTUM : (T : Set G) ∩ U ⊆ M := by
    rintro t ⟨htT, htU⟩
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hzpN] at htT
    obtain ⟨a, ha, b, hb, rfl⟩ := htT
    obtain ⟨z, rfl⟩ := ha
    have hbM : b ∈ M := hb.1
    have hdegree : (z : ZP P) ∈ Set.range (fun w : ZP P => q • w) := by
      obtain ⟨w, hw⟩ := htU
      have hz : n • (z : ZP P) = n • (q • w) := by
        have hbd : d b = 1 := hb.2
        have hzw := hw.symm
        apply Multiplicative.ext
        simpa [map_mul, map_zpow, hds, hbd, nsmul_eq_mul, mul_comm,
          mul_left_comm, mul_assoc] using congrArg Multiplicative.toAdd hzw
      exact ⟨w, (zpMulNat_injective P hn) hz.symm⟩
    obtain ⟨k, hk⟩ := zp_int_mem_multiple_iff_dvd P q hq hproP z hdegree
    have haM : s ^ z ∈ M.toSubgroup := by
      subst z
      simpa [zpow_mul] using M.toSubgroup.zpow_mem hsq k
    exact M.toSubgroup.mul_mem haM hbM
  apply le_antisymm
  · intro x hx
    have hxS : x ∈ closure (T : Set G) := hx.1
    have hxU : x ∈ U := by
      refine ⟨0, ?_⟩
      simpa [U] using hx.2.symm
    have hxClosure : x ∈ closure ((T : Set G) ∩ U) :=
      hUopen.closure_inter ⟨hxS, hxU⟩
    have hxM : x ∈ M := by
      have h : x ∈ closure (M : Set G) := closure_mono hTUM hxClosure
      change x ∈ closure (M.toSubgroup : Set G) at h
      rw [(M.toSubgroup.isClosed_of_isOpen M.isOpen).closure_eq] at h
      exact h
    exact ⟨hxM, hx.2⟩
  · intro x hx
    exact ⟨lowerInertia_le_frobeniusFixedOpenSubgroup
      d hd_cont hd_surj M s q hq hsq n hn hds hx, hx.2⟩

/-- The form used for a normal finite extension `L ≤ H`. -/
theorem frobeniusFixedOpenSubgroup_inertia_le_lower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (s : G) (hs : s ∈ H) (q : ℕ) (hq : q ≠ 0)
    (hsq : s ^ q ∈ L) (hproP : HasPrimeSupport P q)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    (frobeniusFixedOpenSubgroup d hd_cont hd_surj L s q hq hsq n hn hds).toSubgroup ⊓
        d.ker ≤ L.toSubgroup := by
  have hsNormalizer : s ∈ Subgroup.normalizer L.toSubgroup :=
    (Subgroup.le_normalizer_of_normal_subgroupOf hLH) hs
  rw [frobeniusFixedOpenSubgroup_inf_ker d hd_cont hd_surj L s q hq hsq
    hsNormalizer hproP n hn hds]
  exact inf_le_left

/-- Direct form with the benchmark's global prime-support hypothesis. -/
theorem frobeniusFixedOpenSubgroup_inertia_le_lower_of_globalProP
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hglobal : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      HasPrimeSupport P N.toSubgroup.index)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (s : G) (hs : s ∈ H)
    (hq : (L.toSubgroup.subgroupOf H.toSubgroup).index ≠ 0)
    (hsq : s ^ (L.toSubgroup.subgroupOf H.toSubgroup).index ∈ L)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP P)) :
    (frobeniusFixedOpenSubgroup d hd_cont hd_surj L s
      (L.toSubgroup.subgroupOf H.toSubgroup).index
      hq
      hsq n hn hds).toSubgroup ⊓ d.ker ≤ L.toSubgroup := by
  exact frobeniusFixedOpenSubgroup_inertia_le_lower d hd_cont hd_surj H L hLH
    s hs _ hq
    hsq (relativeOpenSubgroup_index_hasPrimeSupport P hglobal H L hLH)
    n hn hds

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301PositiveFiniteLift.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

/-- Every finite-index degree coset has a strictly positive integral
representative. The finite CRT argument applies to arbitrary `P`. -/
theorem zp_positiveCosetRepresentatives (P : Set Nat.Primes) :
    PositiveCosetRepresentatives (zpIntegralTarget P) := by
  intro J hJ z
  have hOpenJ : IsOpen (J : Set (Multiplicative (ZP P))) :=
    zp_finiteIndexSubgroup_isOpen P J hJ
  have hOpenCoset : IsOpen {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J} :=
    hOpenJ.preimage (continuous_const.mul continuous_id)
  have hNonempty : {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J}.Nonempty :=
    ⟨z, by simp⟩
  have hDense : DenseRange (fun n : ℕ => (zpIntegralTarget P).positive n) := by
    have h := zp_nat_diagonal_dense P
    have hOfAdd : DenseRange (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) :=
      (show Function.Surjective (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P))
        from fun x => ⟨x.toAdd, rfl⟩).denseRange
    exact hOfAdd.comp h continuous_ofAdd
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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {P : Set Nat.Primes}

/-- Every coset of a normal open subgroup within `H` has a representative
whose normalized degree is a positive diagonal integer. -/
theorem DegreeData.exists_positive_normalized_finiteLift
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :
    ∃ s : H.toSubgroup,
      (QuotientGroup.mk s : H.toSubgroup ⧸
        L.toSubgroup.subgroupOf H.toSubgroup) = q ∧
      ∃ n : ℕ, 0 < n ∧
        D.normalizedDegree H s = Multiplicative.ofAdd (n : ZP P) := by
  let DH : DegreeData H.toSubgroup (ZP P) :=
    { target := zpIntegralTarget P
      degree := D.normalizedDegree H
      degree_surjective := D.normalizedDegree_surjective H }
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  obtain ⟨s, hs, n, hn, hd⟩ :=
    DH.exists_positive_degree_quotientRepresentative
      (zp_positiveCosetRepresentatives P)
      (L.toSubgroup.subgroupOf H.toSubgroup) q
  exact ⟨s, hs, n, hn, hd⟩

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301ActualUnramifiedPrimeBridge.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- A chosen base element of valuation one has a prime-valued lift to every
open fixed field. This uses only the base valuation's actual norm image. -/
theorem actual_exists_normalized_prime
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H : OpenSubgroup G) :
    ∃ pi : Fixed (A := A) H,
      (v.toPValuation hd).valuation H pi =
        Multiplicative.ofAdd (1 : ZP P) := by
  obtain ⟨b, hb⟩ := v.integers 1
  have hrange : (v.valuation b) ^ residueDegree d H ∈
      Set.range (fun a : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (v.valuation a) ^ residueDegree d H) := ⟨b, rfl⟩
  rw [← v.norm_image H] at hrange
  obtain ⟨pi, hpi⟩ := hrange
  refine ⟨pi, zp_pow_injective (residueDegree_ne_zero hd H) ?_⟩
  change v.valuation (openNorm H ⊤ le_top pi) =
    (v.valuation b) ^ residueDegree d H at hpi
  change ((v.toPValuation hd).valuation H pi) ^ residueDegree d H =
    (Multiplicative.ofAdd (1 : ZP P)) ^ residueDegree d H
  rw [(v.toPValuation hd).normalized H pi]
  change v.normalizedHom hd ⊤ (openNorm H ⊤ le_top pi) = _
  rw [v.normalizedHom_top]
  simpa only [hb] using hpi

/-- Unramified unit surjectivity puts the ratio of two normalized primes in
the actual finite lower norm subgroup. -/
theorem actual_unramified_prime_ratio_norm
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hunramified : H.toSubgroup ⊓ d.ker ≤ L.toSubgroup)
    (st : H) (hst : d st = Multiplicative.ofAdd (residueDegree d H : ZP P))
    (pi1 pi2 : Fixed (A := A) H)
    (hpi1 : (v.toPValuation hd).valuation H pi1 =
      Multiplicative.ofAdd (1 : ZP P))
    (hpi2 : (v.toPValuation hd).valuation H pi2 =
      Multiplicative.ofAdd (1 : ZP P)) :
    pi1 * pi2⁻¹ ∈ (openNorm L H hLH).range := by
  have hu : (v.toPValuation hd).valuation H (pi1 * pi2⁻¹) = 1 := by
    rw [map_mul, map_inv, hpi1, hpi2, mul_inv_cancel]
  obtain ⟨w, _, hw⟩ := (hc H L hLH hnormal hunramified st hst).1
    (pi1 * pi2⁻¹) hu
  exact ⟨w, hw⟩

/-- Any two normalized prime choices define the same class after taking the
actual norm from an unramified lower field. -/
theorem actual_unramified_prime_class_independent
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hunramified : H.toSubgroup ⊓ d.ker ≤ L.toSubgroup)
    (st : H) (hst : d st = Multiplicative.ofAdd (residueDegree d H : ZP P))
    (pi1 pi2 : Fixed (A := A) H)
    (hpi1 : (v.toPValuation hd).valuation H pi1 =
      Multiplicative.ofAdd (1 : ZP P))
    (hpi2 : (v.toPValuation hd).valuation H pi2 =
      Multiplicative.ofAdd (1 : ZP P)) :
    (QuotientGroup.mk pi1 : Fixed (A := A) H ⧸ (openNorm L H hLH).range) =
      QuotientGroup.mk pi2 := by
  apply QuotientGroup.eq.mpr
  change pi1⁻¹ * pi2 ∈ (openNorm L H hLH).range
  have h := actual_unramified_prime_ratio_norm hd v hc H L hLH hnormal
    hunramified st hst pi1 pi2 hpi1 hpi2
  convert (openNorm L H hLH).range.inv_mem h using 1
  simp only [mul_inv_rev, inv_inv]
  exact mul_comm pi1⁻¹ pi2

end Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2


end

/- Inlined from .workspace/tmp/NT0301DworkFiniteCandidate.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- A positive normalized-degree representative of a finite Galois coset. -/
structure DworkFiniteLift (D : DegreeData G (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) where
  lift : H.toSubgroup
  exponent : ℕ
  exponent_pos : 0 < exponent
  class_eq : (QuotientGroup.mk lift : H.toSubgroup ⧸
    L.toSubgroup.subgroupOf H.toSubgroup) = q
  normalized_degree : D.normalizedDegree H lift =
    Multiplicative.ofAdd (exponent : ZP P)

namespace DworkFiniteLift

variable {D : DegreeData G (ZP P)} {H L : OpenSubgroup G}
  {hLH : L ≤ H} [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
  {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}

/-- A positive normalized degree becomes a positive raw degree after
multiplication by the residue degree of the upper field. -/
theorem raw_degree (F : DworkFiniteLift D H L hLH q) :
    D.degree F.lift.1 =
      Multiplicative.ofAdd ((F.exponent * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
  apply Multiplicative.ext
  have h := D.residueDegree_nsmul_normalizedDegree H F.lift
  rw [F.normalized_degree] at h
  change (D.residueDegree H.toSubgroup : ZP P) * F.exponent =
    (D.degree F.lift.1).toAdd at h
  rw [← h]
  ext p
  simp [mul_comm]

theorem index_ne_zero (_F : DworkFiniteLift D H L hLH q) :
    (L.toSubgroup.subgroupOf H.toSubgroup).index ≠ 0 := by
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  exact (L.toSubgroup.subgroupOf H.toSubgroup).index_ne_zero_of_finite

theorem lift_pow_index_mem_lower (F : DworkFiniteLift D H L hLH q) :
    (F.lift.1 : G) ^ (L.toSubgroup.subgroupOf H.toSubgroup).index ∈ L := by
  have h := (L.toSubgroup.subgroupOf H.toSubgroup).pow_index_mem F.lift
  exact h

/-- The actual open fixed-field subgroup generated by this Frobenius lift
and the lower inertia group. -/
noncomputable def fixedField (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    OpenSubgroup G :=
  frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj
    L F.lift.1 (L.toSubgroup.subgroupOf H.toSubgroup).index
    F.index_ne_zero F.lift_pow_index_mem_lower
    (F.exponent * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt F.exponent_pos) (D.residueDegree_open_ne_zero H))
    F.raw_degree

theorem fixedField_le (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    F.fixedField hd_cont hd_surj ≤ H := by
  exact frobeniusFixedOpenSubgroup_le D.degree.toMonoidHom hd_cont hd_surj
    L H hLH F.lift.1 F.lift.2
    (L.toSubgroup.subgroupOf H.toSubgroup).index F.index_ne_zero
    F.lift_pow_index_mem_lower
    (F.exponent * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt F.exponent_pos) (D.residueDegree_open_ne_zero H))
    F.raw_degree

theorem lift_mem_fixedField (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    F.lift.1 ∈ F.fixedField hd_cont hd_surj := by
  exact mem_frobeniusFixedOpenSubgroup_generator D.degree.toMonoidHom
    hd_cont hd_surj L F.lift.1
    (L.toSubgroup.subgroupOf H.toSubgroup).index F.index_ne_zero
    F.lift_pow_index_mem_lower
    (F.exponent * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt F.exponent_pos) (D.residueDegree_open_ne_zero H))
    F.raw_degree

theorem lower_inertia_le_fixedField (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    L.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      (F.fixedField hd_cont hd_surj).toSubgroup := by
  exact lowerInertia_le_frobeniusFixedOpenSubgroup D.degree.toMonoidHom
    hd_cont hd_surj L F.lift.1
    (L.toSubgroup.subgroupOf H.toSubgroup).index F.index_ne_zero
    F.lift_pow_index_mem_lower
    (F.exponent * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt F.exponent_pos) (D.residueDegree_open_ne_zero H))
    F.raw_degree

/-- A prime at the Frobenius fixed field chosen from the actual base
valuation and its norm-image axiom. -/
noncomputable def chosenPrime (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    Fixed (A := A) (F.fixedField hd_cont hd_surj) :=
  Classical.choose
    (Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2.actual_exists_normalized_prime
      hd_surj v (F.fixedField hd_cont hd_surj))

theorem chosenPrime_valuation (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    (v.toPValuation hd_surj).valuation (F.fixedField hd_cont hd_surj)
      (F.chosenPrime hd_cont hd_surj v) =
        Multiplicative.ofAdd (1 : ZP P) :=
  Classical.choose_spec
    (Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2.actual_exists_normalized_prime
      hd_surj v (F.fixedField hd_cont hd_surj))

/-- The fixed field's residue degree divides the lift's raw integral degree. -/
theorem fixedField_residueDegree_dvd_raw (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup ∣
      F.exponent * D.residueDegree H.toSubgroup := by
  let S := F.fixedField hd_cont hd_surj
  let J := D.subgroupImage S.toSubgroup
  letI : J.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ J) :=
    (J.index_ne_zero_iff_finite).mp (D.residueDegree_open_ne_zero S)
  have hmem : D.degree F.lift.1 ∈ J :=
    ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj, rfl⟩
  have hraw : (zpIntegralTarget P).positive
      (F.exponent * D.residueDegree H.toSubgroup) = D.degree F.lift.1 := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using F.raw_degree.symm
  have hpowraw : ((zpIntegralTarget P).positive 1) ^
      (F.exponent * D.residueDegree H.toSubgroup) = D.degree F.lift.1 := by
    simp only [zp_positive_eq_pow_one P 1, pow_one]
    calc
      Multiplicative.ofAdd (1 : ZP P) ^
          (F.exponent * D.residueDegree H.toSubgroup) =
          (zpIntegralTarget P).positive
            (F.exponent * D.residueDegree H.toSubgroup) := by
              simpa [zpIntegralTarget, IntegralDegreeTarget.positive] using
                (zp_positive_eq_pow_one P
                  (F.exponent * D.residueDegree H.toSubgroup)).symm
      _ = _ := hraw
  have hpow :
      (QuotientGroup.mk ((zpIntegralTarget P).positive 1) :
        (Multiplicative (ZP P)) ⧸ J) ^
          (F.exponent * D.residueDegree H.toSubgroup) = 1 := by
    have hm : ((zpIntegralTarget P).positive 1) ^
        (F.exponent * D.residueDegree H.toSubgroup) ∈ J := by
      rw [hpowraw]
      exact hmem
    simpa only [map_pow] using (QuotientGroup.eq_one_iff _).mpr hm
  change J.index ∣ _
  rw [← zp_finiteQuotient_diagonal_order P J]
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

/-- The prime entering the Dwork formula has the normalized valuation
specified by the raw degree of the selected Frobenius lift. -/
noncomputable def targetPrime (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    Fixed (A := A) (F.fixedField hd_cont hd_surj) :=
  (F.chosenPrime hd_cont hd_surj v) ^
    ((F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup)

theorem targetPrime_valuation (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    ((v.toPValuation hd_surj).valuation (F.fixedField hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v)) ^
        D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup =
          D.degree F.lift.1 := by
  simp only [targetPrime, map_pow, chosenPrime_valuation, ← pow_mul]
  rw [Nat.div_mul_cancel (F.fixedField_residueDegree_dvd_raw hd_cont hd_surj)]
  calc
    Multiplicative.ofAdd (1 : ZP P) ^
        (F.exponent * D.residueDegree H.toSubgroup) =
        (zpIntegralTarget P).positive
          (F.exponent * D.residueDegree H.toSubgroup) := by
            simpa [zpIntegralTarget, IntegralDegreeTarget.positive] using
              (zp_positive_eq_pow_one P
                (F.exponent * D.residueDegree H.toSubgroup)).symm
    _ = D.degree F.lift.1 := by
      simpa [zpIntegralTarget, IntegralDegreeTarget.positive] using F.raw_degree.symm

/-- The candidate Dwork value in the actual finite norm quotient. -/
noncomputable def normClassValue (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    Fixed (A := A) H ⧸ (openNorm L H hLH).range :=
  QuotientGroup.mk
    (openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v))

end DworkFiniteLift

/-- Package any positive-degree representative of a finite coset as a
concrete Dwork lift. -/
def DworkFiniteLift.ofPositiveRawDegree
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup)
    (st : H.toSubgroup) (n : ℕ) (hn : 0 < n)
    (hq : (QuotientGroup.mk st : H.toSubgroup ⧸
      L.toSubgroup.subgroupOf H.toSubgroup) = q)
    (hraw : D.degree st.1 =
      Multiplicative.ofAdd ((n * D.residueDegree H.toSubgroup : ℕ) : ZP P)) :
    DworkFiniteLift D H L hLH q where
  lift := st
  exponent := n
  exponent_pos := hn
  class_eq := hq
  normalized_degree := by
    apply Multiplicative.ext
    apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H st).toAdd =
      D.residueDegree H.toSubgroup • (n : ZP P)
    rw [D.residueDegree_nsmul_normalizedDegree H]
    rw [hraw]
    ext p
    simp [mul_comm]

/-- The selected finite coset admits the concrete positive Dwork lift. -/
noncomputable def chosenDworkFiniteLift
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :
    DworkFiniteLift D H L hLH q := by
  let e := D.exists_positive_normalized_finiteLift H L hLH q
  let s := Classical.choose e
  let hs := Classical.choose_spec e
  let n := Classical.choose hs.2
  let hn := Classical.choose_spec hs.2
  exact ⟨s, n, hn.1, hs.1, hn.2⟩

/-- The finite Dwork candidate on the actual quotient `H/L`, before
independence of the positive lift and multiplicativity are established. -/
noncomputable def finiteDworkCandidate
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) →
      (Fixed (A := A) H ⧸ (openNorm L H hLH).range) :=
  fun q => (chosenDworkFiniteLift D H L hLH q).normClassValue hd_cont hd_surj v

/-- Specialization of the finite candidate to the benchmark's source
degree homomorphism and single base valuation. -/
noncomputable def actualFiniteDworkCandidate
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal] :
    (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) →
      (Fixed (A := A) H ⧸ (openNorm L H hLH).range) :=
  finiteDworkCandidate (zpDegreeData P d hd_cont hd_surj)
    H L hLH hd_cont hd_surj v

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301ActualPrimeClassIndependence.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- The unramified unit condition removes all ambiguity in the prime chosen
at a Frobenius fixed field, even when its valuation is not one. -/
theorem actual_frobenius_prime_norm_class_independent
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd_surj))
    (H L S : OpenSubgroup G) (hLH : L ≤ H) (hSH : S ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hunram : S.toSubgroup ⊓ d.ker ≤ L.toSubgroup)
    (pi1 pi2 : Fixed (A := A) S)
    (hval : (v.toPValuation hd_surj).valuation S pi1 =
      (v.toPValuation hd_surj).valuation S pi2) :
    (QuotientGroup.mk (openNorm S H hSH pi1) :
      Fixed (A := A) H ⧸ (openNorm L H hLH).range) =
      QuotientGroup.mk (openNorm S H hSH pi2) := by
  let T : OpenSubgroup G := S ⊓ L
  have hTS : T ≤ S := inf_le_left
  have hTL : T ≤ L := inf_le_right
  have hTnormal : ∀ g ∈ S, ∀ x ∈ T, g * x * g⁻¹ ∈ T := by
    intro g hg x hx
    change g * x * g⁻¹ ∈ S.toSubgroup ⊓ L.toSubgroup
    refine ⟨S.toSubgroup.mul_mem (S.toSubgroup.mul_mem hg
      ((show (x : G) ∈ S from hTS hx))) (S.toSubgroup.inv_mem hg), ?_⟩
    exact hnormal g (hSH hg) x (hTL hx)
  have hT_unram : S.toSubgroup ⊓ d.ker ≤ T.toSubgroup := by
    intro g hg
    change g ∈ S.toSubgroup ⊓ L.toSubgroup
    exact ⟨hg.1, hunram hg⟩
  let D := zpDegreeData P d hd_cont hd_surj
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius S
  have hst' : d st.1 = Multiplicative.ofAdd (residueDegree d S : ZP P) := by
    simpa [D, IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  let u : Fixed (A := A) S := pi1 * pi2⁻¹
  have hu : (v.toPValuation hd_surj).valuation S u = 1 := by
    simp [u, hval]
  obtain ⟨w, _, hw⟩ := (hc S T hTS hTnormal hT_unram st hst').1 u hu
  have hnorm : openNorm S H hSH u ∈ (openNorm L H hLH).range := by
    refine ⟨openNorm T L hTL w, ?_⟩
    calc
      openNorm L H hLH (openNorm T L hTL w) =
          openNorm T H (hTL.trans hLH) w :=
            actual_openNorm_trans_apply T L H hTL hLH w
      _ = openNorm S H hSH (openNorm T S hTS w) :=
        (actual_openNorm_trans_apply T S H hTS hSH w).symm
      _ = openNorm S H hSH u := by rw [hw]
  apply QuotientGroup.eq.mpr
  have hu' : openNorm S H hSH u =
      (openNorm S H hSH pi1) * (openNorm S H hSH pi2)⁻¹ := by
    simp [u]
  rw [hu'] at hnorm
  convert (openNorm L H hLH).range.inv_mem hnorm using 1
  simp only [mul_inv_rev, inv_inv]
  exact mul_comm (openNorm S H hSH pi1)⁻¹ (openNorm S H hSH pi2)

/-- The corrected finite candidate satisfies the exact Dwork formula for
every prime with the prescribed valuation at its chosen fixed field. -/
theorem DworkFiniteLift.normClassValue_eq_of_valuation
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hunram : (F.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (pi : Fixed (A := A) (F.fixedField hd_cont hd_surj))
    (hpi : ((v.toPValuation hd_surj).valuation
      (F.fixedField hd_cont hd_surj) pi) ^
        D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup =
          D.degree F.lift.1) :
    F.normClassValue hd_cont hd_surj v =
      QuotientGroup.mk (openNorm (F.fixedField hd_cont hd_surj) H
        (F.fixedField_le hd_cont hd_surj) pi) := by
  let S := F.fixedField hd_cont hd_surj
  have hval : (v.toPValuation hd_surj).valuation S
      (F.targetPrime hd_cont hd_surj v) =
      (v.toPValuation hd_surj).valuation S pi := by
    apply zp_pow_injective (D.residueDegree_open_ne_zero S)
    exact (F.targetPrime_valuation hd_cont hd_surj v).trans hpi.symm
  exact actual_frobenius_prime_norm_class_independent hd_cont hd_surj v
    hc H L S hLH (F.fixedField_le hd_cont hd_surj) hnormal hunram
    (F.targetPrime hd_cont hd_surj v) pi hval

/-- A lift in the lower subgroup has trivial Dwork norm class. -/
theorem DworkFiniteLift.normClassValue_eq_one_of_lift_mem_lower
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hFl : F.lift.1 ∈ L) : F.normClassValue hd_cont hd_surj v = 1 := by
  have hSL : F.fixedField hd_cont hd_surj ≤ L := by
    exact frobeniusFixedOpenSubgroup_le D.degree.toMonoidHom hd_cont hd_surj
      L L le_rfl F.lift.1 hFl
      (L.toSubgroup.subgroupOf H.toSubgroup).index F.index_ne_zero
      F.lift_pow_index_mem_lower
      (F.exponent * D.residueDegree H.toSubgroup)
      (mul_ne_zero (Nat.ne_of_gt F.exponent_pos)
        (D.residueDegree_open_ne_zero H)) F.raw_degree
  apply (QuotientGroup.eq_one_iff _).mpr
  let pi := F.targetPrime hd_cont hd_surj v
  refine ⟨openNorm (F.fixedField hd_cont hd_surj) L hSL pi, ?_⟩
  exact actual_openNorm_trans_apply (F.fixedField hd_cont hd_surj) L H
    hSL hLH pi

theorem actualFiniteDworkCandidate_one
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal] :
    actualFiniteDworkCandidate P d hd_cont hd_surj v H L hLH 1 = 1 := by
  let D := zpDegreeData P d hd_cont hd_surj
  let F := chosenDworkFiniteLift D H L hLH 1
  have hFl : F.lift.1 ∈ L := by
    exact (QuotientGroup.eq_one_iff F.lift).mp F.class_eq
  exact F.normClassValue_eq_one_of_lift_mem_lower hd_cont hd_surj v hFl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualProPSupportBridge.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem relativeIndex_hasPrimeSupport
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (H L : OpenSubgroup G) (hLH : L ≤ H) :
    HasPrimeSupport P (L.toSubgroup.subgroupOf H.toSubgroup).index := by
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      L.isOpen L.one_mem
  let Nopen : OpenSubgroup G := N.toOpenSubgroup
  have hNL : Nopen ≤ L := by
    intro x hx
    exact hN hx
  have hNnorm : Nopen.toSubgroup.Normal := N.isNormal'
  intro q hq hqd
  have hrel : (L.toSubgroup.subgroupOf H.toSubgroup).index ∣
      L.toSubgroup.index := by
    exact Subgroup.relIndex_dvd_index_of_le hLH
  have hindex : L.toSubgroup.index ∣ Nopen.toSubgroup.index :=
    Subgroup.index_dvd_of_le hNL
  exact hproP Nopen hNnorm q hq (hqd.trans (hrel.trans hindex))

theorem DworkFiniteLift.fixedField_inertia_le_lower
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index) :
    (F.fixedField hd_cont hd_surj).toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      L.toSubgroup := by
  exact frobeniusFixedOpenSubgroup_inertia_le_lower D.degree.toMonoidHom
    hd_cont hd_surj H L hLH F.lift.1 F.lift.2
    (L.toSubgroup.subgroupOf H.toSubgroup).index F.index_ne_zero
    F.lift_pow_index_mem_lower hsupport
    (F.exponent * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt F.exponent_pos)
      (D.residueDegree_open_ne_zero H)) F.raw_degree

theorem actualFiniteDworkCandidate_chosenLift_formula
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup)
    (pi : Fixed (A := A)
      ((chosenDworkFiniteLift (zpDegreeData P d hd_cont hd_surj)
        H L hLH q).fixedField hd_cont hd_surj))
    (hpi : ((v.toPValuation hd_surj).valuation
      ((chosenDworkFiniteLift (zpDegreeData P d hd_cont hd_surj)
        H L hLH q).fixedField hd_cont hd_surj) pi) ^
      residueDegree d
        ((chosenDworkFiniteLift (zpDegreeData P d hd_cont hd_surj)
          H L hLH q).fixedField hd_cont hd_surj) =
        d (chosenDworkFiniteLift (zpDegreeData P d hd_cont hd_surj)
          H L hLH q).lift.1) :
    actualFiniteDworkCandidate P d hd_cont hd_surj v H L hLH q =
      QuotientGroup.mk
        (openNorm _ H
          ((chosenDworkFiniteLift (zpDegreeData P d hd_cont hd_surj)
            H L hLH q).fixedField_le hd_cont hd_surj) pi) := by
  let D := zpDegreeData P d hd_cont hd_surj
  let F := chosenDworkFiniteLift D H L hLH q
  have hs := relativeIndex_hasPrimeSupport hproP H L hLH
  have hI := F.fixedField_inertia_le_lower hd_cont hd_surj hs
  exact F.normClassValue_eq_of_valuation hd_cont hd_surj v hc
    hnormal hI pi hpi

/-- The arbitrary source Frobenius lift gives exactly the source norm formula.
This construction is indexed by the supplied lift; comparison between lifts
is the outstanding descent obligation. -/
theorem DworkFiniteLift.ofPositiveRawDegree_formula
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (st : H.toSubgroup) (n : ℕ) (hn : 0 < n)
    (hraw : d st.1 =
      Multiplicative.ofAdd ((n * residueDegree d H : ℕ) : ZP P))
    (S : OpenSubgroup G) (hSH : S ≤ H)
    (hS : closure ((Subgroup.zpowers (st : G) ⊔
      (L.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) = (S : Set G))
    (pi : Fixed (A := A) S)
    (hpi : ((v.toPValuation hd_surj).valuation S pi) ^
      residueDegree d S = d st.1) :
    (DworkFiniteLift.ofPositiveRawDegree
      (zpDegreeData P d hd_cont hd_surj) H L hLH
      (QuotientGroup.mk st) st n hn rfl hraw).normClassValue
        hd_cont hd_surj v =
      QuotientGroup.mk (openNorm S H hSH pi) := by
  let D := zpDegreeData P d hd_cont hd_surj
  let F : DworkFiniteLift D H L hLH (QuotientGroup.mk st) :=
    DworkFiniteLift.ofPositiveRawDegree D H L hLH
      (QuotientGroup.mk st) st n hn rfl hraw
  have hSF : S = F.fixedField hd_cont hd_surj := by
    apply OpenSubgroup.ext
    intro x
    change x ∈ S.toSubgroup ↔ x ∈
      (Subgroup.zpowers (st : G) ⊔ (L.toSubgroup ⊓ d.ker)).topologicalClosure
    change x ∈ S.toSubgroup ↔ x ∈ closure
      ((Subgroup.zpowers (st : G) ⊔
        (L.toSubgroup ⊓ d.ker) : Subgroup G) : Set G)
    exact (Set.ext_iff.mp hS.symm x)
  subst S
  have hs := relativeIndex_hasPrimeSupport hproP H L hLH
  have hI := F.fixedField_inertia_le_lower hd_cont hd_surj hs
  exact F.normClassValue_eq_of_valuation hd_cont hd_surj v hc
    hnormal hI pi hpi


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ReciprocityMulArbitraryProP.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

private theorem valuation_pow_transport
    (D : DegreeData G (ZP P))
    (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (S T : OpenSubgroup G) (hST : S = T) (pi : Fixed (A := A) S) :
    ((v.toPValuation hd_surj).valuation T
      (cast (congrArg (fun U : OpenSubgroup G => (Fixed (A := A) U : Type _)) hST) pi)) ^
        D.residueDegree T.toSubgroup =
      ((v.toPValuation hd_surj).valuation S pi) ^
        D.residueDegree S.toSubgroup := by
  cases hST
  rfl

private theorem normClass_transport
    (D : DegreeData G (ZP P))
    (H L S T : OpenSubgroup G) (hLH : L ≤ H)
    (hSH : S ≤ H) (hTH : T ≤ H)
    (hST : S = T) (pi : Fixed (A := A) S) :
    (QuotientGroup.mk (openNorm S H hSH pi) :
      Fixed (A := A) H ⧸ (openNorm L H hLH).range) =
    QuotientGroup.mk (openNorm T H hTH
      (cast (congrArg (fun U : OpenSubgroup G => (Fixed (A := A) U : Type _)) hST) pi)) := by
  cases hST
  rfl

/-- The quotient endpoint for arbitrary Frobenius fixed fields. A finite
norm relation at the upper field is precisely what the unramified correction
calculation must supply. -/
theorem dwork_normClass_mul_of_finite_norm_relation
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q1 q2 q3 : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F1 : DworkFiniteLift D H L hLH q1)
    (F2 : DworkFiniteLift D H L hLH q2)
    (F3 : DworkFiniteLift D H L hLH q3)
    (hrelation :
      (openNorm (F3.fixedField hd_cont hd_surj) H
          (F3.fixedField_le hd_cont hd_surj)
          (F3.targetPrime hd_cont hd_surj v))⁻¹ *
        (openNorm (F1.fixedField hd_cont hd_surj) H
          (F1.fixedField_le hd_cont hd_surj)
          (F1.targetPrime hd_cont hd_surj v) *
        openNorm (F2.fixedField hd_cont hd_surj) H
          (F2.fixedField_le hd_cont hd_surj)
          (F2.targetPrime hd_cont hd_surj v)) ∈
        (openNorm L H hLH).range) :
    F3.normClassValue hd_cont hd_surj v =
      F1.normClassValue hd_cont hd_surj v *
        F2.normClassValue hd_cont hd_surj v := by
  apply QuotientGroup.eq.mpr
  simpa only [DworkFiniteLift.normClassValue, ← map_mul] using hrelation

/-- Multiplication of Dwork classes when the three positive lifts have the
same Frobenius fixed field. The general product calculation must compare
distinct fixed fields. -/
theorem dwork_normClass_mul_of_fixedField_eq
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    {q1 q2 q3 : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F1 : DworkFiniteLift D H L hLH q1)
    (F2 : DworkFiniteLift D H L hLH q2)
    (F3 : DworkFiniteLift D H L hLH q3)
    (hdegree : D.degree F3.lift.1 =
      D.degree F1.lift.1 * D.degree F2.lift.1)
    (hS2 : F2.fixedField hd_cont hd_surj = F1.fixedField hd_cont hd_surj)
    (hS3 : F3.fixedField hd_cont hd_surj = F1.fixedField hd_cont hd_surj) :
    F3.normClassValue hd_cont hd_surj v =
      F1.normClassValue hd_cont hd_surj v *
        F2.normClassValue hd_cont hd_surj v := by
  let S := F1.fixedField hd_cont hd_surj
  let p1 := F1.targetPrime hd_cont hd_surj v
  let p2 : Fixed (A := A) S :=
    cast (congrArg (fun T : OpenSubgroup G => (Fixed (A := A) T : Type _)) hS2)
      (F2.targetPrime hd_cont hd_surj v)
  let p3 : Fixed (A := A) S :=
    cast (congrArg (fun T : OpenSubgroup G => (Fixed (A := A) T : Type _)) hS3)
      (F3.targetPrime hd_cont hd_surj v)
  have hs : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index :=
    relativeIndex_hasPrimeSupport hproP H L hLH
  have hI : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup :=
    F1.fixedField_inertia_le_lower hd_cont hd_surj hs
  have hval : (v.toPValuation hd_surj).valuation S p3 =
      (v.toPValuation hd_surj).valuation S (p1 * p2) := by
    apply zp_pow_injective (D.residueDegree_open_ne_zero S)
    rw [map_mul]
    simp only [mul_pow]
    have hv1 := F1.targetPrime_valuation hd_cont hd_surj v
    have hv2 := F2.targetPrime_valuation hd_cont hd_surj v
    have hv3 := F3.targetPrime_valuation hd_cont hd_surj v
    have hv2' : ((v.toPValuation hd_surj).valuation S p2) ^
        D.residueDegree S.toSubgroup = D.degree F2.lift.1 := by
      exact (valuation_pow_transport D hd_surj v _ S hS2
        (F2.targetPrime hd_cont hd_surj v)).trans hv2
    have hv3' : ((v.toPValuation hd_surj).valuation S p3) ^
        D.residueDegree S.toSubgroup = D.degree F3.lift.1 := by
      exact (valuation_pow_transport D hd_surj v _ S hS3
        (F3.targetPrime hd_cont hd_surj v)).trans hv3
    rw [hv3', hv2']
    rw [show ((v.toPValuation hd_surj).valuation S p1) ^
        D.residueDegree S.toSubgroup = D.degree F1.lift.1 from hv1]
    exact hdegree
  have hclass := actual_frobenius_prime_norm_class_independent
    hd_cont hd_surj v hc H L S hLH (F1.fixedField_le hd_cont hd_surj)
    hnormal hI p3 (p1 * p2) hval
  rw [show F3.normClassValue hd_cont hd_surj v =
      QuotientGroup.mk (openNorm S H (F1.fixedField_le hd_cont hd_surj) p3) by
        exact normClass_transport D H L _ S hLH
          (F3.fixedField_le hd_cont hd_surj)
          (F1.fixedField_le hd_cont hd_surj) hS3
          (F3.targetPrime hd_cont hd_surj v),
    show F2.normClassValue hd_cont hd_surj v =
      QuotientGroup.mk (openNorm S H (F1.fixedField_le hd_cont hd_surj) p2) by
        exact normClass_transport D H L _ S hLH
          (F2.fixedField_le hd_cont hd_surj)
          (F1.fixedField_le hd_cont hd_surj) hS2
          (F2.targetPrime hd_cont hd_surj v)]
  simpa [DworkFiniteLift.normClassValue, S, p1, map_mul] using hclass

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301SameDegreeLiftComparison.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem frobenius_closure_eq_of_difference_in_inertia
    (N : Subgroup G) (s t : G) (h : t * s⁻¹ ∈ N) :
    (Subgroup.zpowers s ⊔ N).topologicalClosure =
      (Subgroup.zpowers t ⊔ N).topologicalClosure := by
  have hs : Subgroup.zpowers s ⊔ N = Subgroup.zpowers t ⊔ N := by
    apply le_antisymm
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        have hN : (t * s⁻¹)⁻¹ ∈ N := N.inv_mem h
        have ht : t ∈ Subgroup.zpowers t ⊔ N :=
          (le_sup_left : Subgroup.zpowers t ≤ Subgroup.zpowers t ⊔ N)
            (Subgroup.mem_zpowers t)
        have hn : (t * s⁻¹)⁻¹ ∈ Subgroup.zpowers t ⊔ N :=
          (le_sup_right : N ≤ Subgroup.zpowers t ⊔ N) hN
        convert (Subgroup.zpowers t ⊔ N).mul_mem hn ht using 1 <;> group
      · exact le_sup_right
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        have hn : t * s⁻¹ ∈ Subgroup.zpowers s ⊔ N :=
          (le_sup_right : N ≤ Subgroup.zpowers s ⊔ N) h
        have hs : s ∈ Subgroup.zpowers s ⊔ N :=
          (le_sup_left : Subgroup.zpowers s ≤ Subgroup.zpowers s ⊔ N)
            (Subgroup.mem_zpowers s)
        convert (Subgroup.zpowers s ⊔ N).mul_mem hn hs using 1 <;> group
      · exact le_sup_right
  rw [hs]

theorem DworkFiniteLift.fixedField_eq_of_same_coset_degree
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ F₂ : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hdeg : D.degree F₁.lift.1 = D.degree F₂.lift.1) :
    F₁.fixedField hd_cont hd_surj = F₂.fixedField hd_cont hd_surj := by
  have hcoset : F₂.lift.1 * F₁.lift.1⁻¹ ∈ L := by
    have hq : (QuotientGroup.mk F₂.lift :
      H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
        QuotientGroup.mk F₁.lift := F₂.class_eq.trans F₁.class_eq.symm
    have hq' := (QuotientGroup.eq.mp hq.symm)
    have hc := (Subgroup.normal_subgroupOf_iff hLH).mp hN
      _ F₁.lift.1 hq' F₁.lift.2
    convert hc using 1
    change F₂.lift.1 * F₁.lift.1⁻¹ =
      F₁.lift.1 * (F₁.lift.1⁻¹ * F₂.lift.1) * F₁.lift.1⁻¹
    group
  have hI : F₂.lift.1 * F₁.lift.1⁻¹ ∈
      L.toSubgroup ⊓ D.degree.toMonoidHom.ker := by
    refine ⟨hcoset, ?_⟩
    change D.degree (F₂.lift.1 * F₁.lift.1⁻¹) = 1
    rw [map_mul, map_inv, ← hdeg, mul_inv_cancel]
  apply OpenSubgroup.ext
  intro x
  change x ∈ (Subgroup.zpowers F₁.lift.1 ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)).topologicalClosure ↔
    x ∈ (Subgroup.zpowers F₂.lift.1 ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)).topologicalClosure
  rw [frobenius_closure_eq_of_difference_in_inertia _ _ _ hI]

private theorem normClass_eq_of_equal_fields_and_valuation
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd_surj))
    (H L S₁ S₂ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₂H : S₂ ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hI : S₁.toSubgroup ⊓ d.ker ≤ L.toSubgroup)
    (hS : S₁ = S₂)
    (pi₁ : Fixed (A := A) S₁) (pi₂ : Fixed (A := A) S₂)
    (hval : ((v.toPValuation hd_surj).valuation S₁ pi₁) ^ residueDegree d S₁ =
      ((v.toPValuation hd_surj).valuation S₂ pi₂) ^ residueDegree d S₂) :
    (QuotientGroup.mk (openNorm S₁ H hS₁H pi₁) :
      Fixed (A := A) H ⧸ (openNorm L H hLH).range) =
      QuotientGroup.mk (openNorm S₂ H hS₂H pi₂) := by
  cases hS
  have hv : (v.toPValuation hd_surj).valuation S₁ pi₁ =
      (v.toPValuation hd_surj).valuation S₁ pi₂ :=
    zp_pow_injective (residueDegree_ne_zero hd_surj S₁) hval
  exact actual_frobenius_prime_norm_class_independent hd_cont hd_surj v hc
    H L S₁ hLH hS₁H hnormal hI pi₁ pi₂ hv

theorem DworkFiniteLift.normClassValue_eq_of_same_coset_degree
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ F₂ : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (hdeg : D.degree F₁.lift.1 = D.degree F₂.lift.1) :
    F₁.normClassValue hd_cont hd_surj v =
      F₂.normClassValue hd_cont hd_surj v := by
  have hS := F₁.fixedField_eq_of_same_coset_degree F₂ hd_cont hd_surj hdeg
  exact normClass_eq_of_equal_fields_and_valuation hd_cont hd_surj v hc
    H L (F₁.fixedField hd_cont hd_surj) (F₂.fixedField hd_cont hd_surj)
    hLH (F₁.fixedField_le hd_cont hd_surj)
    (F₂.fixedField_le hd_cont hd_surj) hnormal
    (F₁.fixedField_inertia_le_lower hd_cont hd_surj hsupport) hS
    (F₁.targetPrime hd_cont hd_surj v)
    (F₂.targetPrime hd_cont hd_surj v)
    ((F₁.targetPrime_valuation hd_cont hd_surj v).trans
      (hdeg.trans (F₂.targetPrime_valuation hd_cont hd_surj v).symm))


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PositiveLiftDifference.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {P : Set Nat.Primes}

theorem DworkFiniteLift.positive_difference
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ F₂ : DworkFiniteLift D H L hLH q)
    (hn : F₁.exponent < F₂.exponent) :
    ∃ I : DworkFiniteLift D H L hLH 1,
      I.lift.1 ∈ L ∧ F₂.lift = F₁.lift * I.lift := by
  let i : H.toSubgroup := F₁.lift⁻¹ * F₂.lift
  have hiL : i.1 ∈ L := by
    change F₁.lift.1⁻¹ * F₂.lift.1 ∈ L
    have hq : (QuotientGroup.mk F₁.lift :
      H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
        QuotientGroup.mk F₂.lift := F₁.class_eq.trans F₂.class_eq.symm
    have hh := QuotientGroup.eq.mp hq
    exact hh
  let k := F₂.exponent - F₁.exponent
  have hk : 0 < k := Nat.sub_pos_of_lt hn
  have hsum : F₁.exponent + k = F₂.exponent := Nat.add_sub_of_le (Nat.le_of_lt hn)
  have hraw : D.degree i.1 =
      Multiplicative.ofAdd ((k * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
    apply mul_left_cancel (a := D.degree F₁.lift.1)
    calc
      D.degree F₁.lift.1 * D.degree i.1 = D.degree F₂.lift.1 := by
        rw [← map_mul]
        change D.degree (F₁.lift.1 * (F₁.lift.1⁻¹ * F₂.lift.1)) = _
        simp
      _ = Multiplicative.ofAdd
        ((F₂.exponent * D.residueDegree H.toSubgroup : ℕ) : ZP P) := F₂.raw_degree
      _ = D.degree F₁.lift.1 *
        Multiplicative.ofAdd ((k * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
          rw [F₁.raw_degree]
          apply Multiplicative.ext
          ext p
          have hn' : F₂.exponent * D.residueDegree H.toSubgroup =
              F₁.exponent * D.residueDegree H.toSubgroup +
                k * D.residueDegree H.toSubgroup := by
                  rw [← add_mul, hsum]
          simp [hn', Nat.cast_add]
  let I := DworkFiniteLift.ofPositiveRawDegree D H L hLH 1 i k hk
    ((QuotientGroup.eq_one_iff i).mpr hiL) hraw
  refine ⟨I, hiL, ?_⟩
  change F₂.lift = F₁.lift * i
  dsimp [i]
  group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PositiveLiftProduct.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

def DworkFiniteLift.mul
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    DworkFiniteLift D H L hLH (q₁ * q₂) :=
  DworkFiniteLift.ofPositiveRawDegree D H L hLH (q₁ * q₂)
    (F₁.lift * F₂.lift) (F₁.exponent + F₂.exponent)
    (Nat.add_pos_left F₁.exponent_pos _) (by
      calc
        (QuotientGroup.mk (F₁.lift * F₂.lift) :
          H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
            QuotientGroup.mk F₁.lift * QuotientGroup.mk F₂.lift :=
              (QuotientGroup.mk' (L.toSubgroup.subgroupOf H.toSubgroup)).map_mul _ _
        _ = q₁ * q₂ := by rw [F₁.class_eq, F₂.class_eq]) (by
      change D.degree (F₁.lift.1 * F₂.lift.1) = _
      rw [map_mul, F₁.raw_degree, F₂.raw_degree]
      apply Multiplicative.ext
      ext p
      simp [add_mul, Nat.cast_add])

@[simp] theorem DworkFiniteLift.mul_lift
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    (F₁.mul F₂).lift = F₁.lift * F₂.lift := rfl

@[simp] theorem DworkFiniteLift.mul_exponent
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    (F₁.mul F₂).exponent = F₁.exponent + F₂.exponent := rfl

def DworkFiniteLift.mulRightOne
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (I : DworkFiniteLift D H L hLH 1) :
    DworkFiniteLift D H L hLH q :=
  DworkFiniteLift.ofPositiveRawDegree D H L hLH q
    (F.lift * I.lift) (F.exponent + I.exponent)
    (Nat.add_pos_left F.exponent_pos _) (by
      calc
        (QuotientGroup.mk (F.lift * I.lift) :
          H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
            QuotientGroup.mk F.lift * QuotientGroup.mk I.lift :=
              (QuotientGroup.mk' (L.toSubgroup.subgroupOf H.toSubgroup)).map_mul _ _
        _ = q := by rw [F.class_eq, I.class_eq, mul_one]) (by
      change D.degree (F.lift.1 * I.lift.1) = _
      rw [map_mul, F.raw_degree, I.raw_degree]
      apply Multiplicative.ext
      ext p
      simp [add_mul, Nat.cast_add])

@[simp] theorem DworkFiniteLift.mulRightOne_lift
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (I : DworkFiniteLift D H L hLH 1) :
    (F.mulRightOne I).lift = F.lift * I.lift := rfl

@[simp] theorem DworkFiniteLift.mulRightOne_exponent
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (I : DworkFiniteLift D H L hLH 1) :
    (F.mulRightOne I).exponent = F.exponent + I.exponent := rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualUniqueness.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

def HasActualDworkFormula
    (d : G →* Multiplicative (ZP P))
    (v : PValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (r : H.toSubgroup →* (Fixed (A := A) H ⧸
      (openNorm L H hLH).range)) : Prop :=
  (∀ l : L, r ⟨l.val, hLH l.property⟩ = 1) ∧
  (∀ (σ st : H),
    (∃ n : ℕ, 0 < n ∧ d st =
      Multiplicative.ofAdd ((n * residueDegree d H : ℕ) : ZP P)) →
    (st : G) * (σ : G)⁻¹ ∈ L →
    ∀ (S : OpenSubgroup G) (hSH : S ≤ H),
      closure ((Subgroup.zpowers (st : G) ⊔
        (L.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) = (S : Set G) →
      ∀ π : Fixed (A := A) S,
        (v.valuation S π) ^ residueDegree d S = d st →
        r σ = QuotientGroup.mk (openNorm S H hSH π))

theorem actualDworkFormula_unique
    (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (r r' : H.toSubgroup →* (Fixed (A := A) H ⧸
      (openNorm L H hLH).range))
    (hr : HasActualDworkFormula d (v.toPValuation hd_surj) H L hLH r)
    (hr' : HasActualDworkFormula d (v.toPValuation hd_surj) H L hLH r') :
    r = r' := by
  ext σ
  let D := zpDegreeData P d hd_cont hd_surj
  let F := chosenDworkFiniteLift D H L hLH
    (QuotientGroup.mk σ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup)
  have hpre : (F.lift.1 : G) * (σ.1 : G)⁻¹ ∈ L := by
    have hcoset : (σ.1 : G)⁻¹ * F.lift.1 ∈ L := by
      have hq := (QuotientGroup.eq.mp F.class_eq.symm)
      exact hq
    have hc := hnormal σ.1 σ.2 _ hcoset
    convert hc using 1
    group
  let S := F.fixedField hd_cont hd_surj
  have hclosure : closure ((Subgroup.zpowers (F.lift.1 : G) ⊔
      (L.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) = (S : Set G) := by
    rfl
  let pi := F.targetPrime hd_cont hd_surj v
  have hdegree : ∃ n : ℕ, 0 < n ∧ d F.lift.1 =
      Multiplicative.ofAdd ((n * residueDegree d H : ℕ) : ZP P) := by
    exact ⟨F.exponent, F.exponent_pos, F.raw_degree⟩
  have hpi : ((v.toPValuation hd_surj).valuation S pi) ^
      residueDegree d S = d F.lift.1 := F.targetPrime_valuation hd_cont hd_surj v
  exact (hr.2 σ F.lift hdegree hpre S (F.fixedField_le hd_cont hd_surj)
    hclosure pi hpi).trans
      (hr'.2 σ F.lift hdegree hpre S (F.fixedField_le hd_cont hd_surj)
        hclosure pi hpi).symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConditionalFiniteHom.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

def HasFiniteDworkProductLaw
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) : Prop :=
  ∀ {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂),
    (F₁.mul F₂).normClassValue hd_cont hd_surj v =
      F₁.normClassValue hd_cont hd_surj v *
        F₂.normClassValue hd_cont hd_surj v

theorem DworkFiniteLift.normClassValue_eq_of_same_coset_of_productLaw
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ F₂ : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (hmul : HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v) :
    F₁.normClassValue hd_cont hd_surj v =
      F₂.normClassValue hd_cont hd_surj v := by
  rcases lt_trichotomy F₁.exponent F₂.exponent with hlt | heq | hgt
  · obtain ⟨I, hIL, hprod⟩ := F₁.positive_difference F₂ hlt
    have hval := I.normClassValue_eq_one_of_lift_mem_lower
      hd_cont hd_surj v hIL
    have hsame : F₂.normClassValue hd_cont hd_surj v =
        (F₁.mulRightOne I).normClassValue hd_cont hd_surj v := by
      apply DworkFiniteLift.normClassValue_eq_of_same_coset_degree
        F₂ (F₁.mulRightOne I) hd_cont hd_surj v hc hnormal hsupport
      rw [DworkFiniteLift.mulRightOne_lift, ← hprod]
    have hprodclass : (F₁.mulRightOne I).normClassValue hd_cont hd_surj v =
        F₁.normClassValue hd_cont hd_surj v * I.normClassValue hd_cont hd_surj v := by
      simpa only [DworkFiniteLift.mulRightOne, mul_one] using hmul F₁ I
    rw [hsame, hprodclass, hval, mul_one]
  · have hdeg : D.degree F₁.lift.1 = D.degree F₂.lift.1 := by
      rw [F₁.raw_degree, F₂.raw_degree, heq]
    exact F₁.normClassValue_eq_of_same_coset_degree F₂ hd_cont hd_surj v
      hc hnormal hsupport hdeg
  · obtain ⟨I, hIL, hprod⟩ := F₂.positive_difference F₁ hgt
    have hval := I.normClassValue_eq_one_of_lift_mem_lower
      hd_cont hd_surj v hIL
    have hsame : F₁.normClassValue hd_cont hd_surj v =
        (F₂.mulRightOne I).normClassValue hd_cont hd_surj v := by
      apply DworkFiniteLift.normClassValue_eq_of_same_coset_degree
        F₁ (F₂.mulRightOne I) hd_cont hd_surj v hc hnormal hsupport
      rw [DworkFiniteLift.mulRightOne_lift, ← hprod]
    have hprodclass : (F₂.mulRightOne I).normClassValue hd_cont hd_surj v =
        F₂.normClassValue hd_cont hd_surj v * I.normClassValue hd_cont hd_surj v := by
      simpa only [DworkFiniteLift.mulRightOne, mul_one] using hmul F₂ I
    rw [hsame, hprodclass, hval, mul_one]

noncomputable def finiteDworkHom_of_productLaw
    (D : DegreeData G (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (hmul : HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v) :
    (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) →*
      (Fixed (A := A) H ⧸ (openNorm L H hLH).range) where
  toFun := finiteDworkCandidate D H L hLH hd_cont hd_surj v
  map_one' := by
    change (chosenDworkFiniteLift D H L hLH 1).normClassValue
      hd_cont hd_surj v = 1
    have hl : (chosenDworkFiniteLift D H L hLH 1).lift.1 ∈ L := by
      have h := (QuotientGroup.eq_one_iff
        (chosenDworkFiniteLift D H L hLH 1).lift).mp
          (chosenDworkFiniteLift D H L hLH 1).class_eq
      exact h
    exact (chosenDworkFiniteLift D H L hLH 1).normClassValue_eq_one_of_lift_mem_lower
      hd_cont hd_surj v hl
  map_mul' q₁ q₂ := by
    let F₁ := chosenDworkFiniteLift D H L hLH q₁
    let F₂ := chosenDworkFiniteLift D H L hLH q₂
    let F₃ := chosenDworkFiniteLift D H L hLH (q₁ * q₂)
    change F₃.normClassValue hd_cont hd_surj v =
      F₁.normClassValue hd_cont hd_surj v *
        F₂.normClassValue hd_cont hd_surj v
    calc
      F₃.normClassValue hd_cont hd_surj v =
          (F₁.mul F₂).normClassValue hd_cont hd_surj v :=
        F₃.normClassValue_eq_of_same_coset_of_productLaw (F₁.mul F₂)
          hd_cont hd_surj v hc hnormal hsupport hmul
      _ = _ := hmul F₁ F₂

theorem finiteDworkHom_of_productLaw_formula
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hmul : HasFiniteDworkProductLaw (zpDegreeData P d hd_cont hd_surj)
      H L hLH hd_cont hd_surj v) :
    HasActualDworkFormula d (v.toPValuation hd_surj) H L hLH
      ((finiteDworkHom_of_productLaw (zpDegreeData P d hd_cont hd_surj)
        H L hLH hd_cont hd_surj v hc hnormal
        (relativeIndex_hasPrimeSupport hproP H L hLH) hmul).comp
          (QuotientGroup.mk' (L.toSubgroup.subgroupOf H.toSubgroup))) := by
  constructor
  · intro l
    change (finiteDworkHom_of_productLaw (zpDegreeData P d hd_cont hd_surj)
      H L hLH hd_cont hd_surj v hc hnormal
      (relativeIndex_hasPrimeSupport hproP H L hLH) hmul)
        (QuotientGroup.mk (⟨l.1, hLH l.2⟩ : H.toSubgroup)) = 1
    have hq : (QuotientGroup.mk (⟨l.1, hLH l.2⟩ : H.toSubgroup) :
        H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) = 1 := by
      exact (QuotientGroup.eq_one_iff _).mpr l.2
    rw [hq, map_one]
  · intro σ st ⟨n, hn, hraw⟩ hpre S hSH hS pi hpi
    let D := zpDegreeData P d hd_cont hd_surj
    let F := DworkFiniteLift.ofPositiveRawDegree D H L hLH
      (QuotientGroup.mk st) st n hn rfl hraw
    let C := chosenDworkFiniteLift D H L hLH (QuotientGroup.mk st)
    have hq : (QuotientGroup.mk st :
      H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) =
        QuotientGroup.mk σ := by
      apply QuotientGroup.eq.mpr
      have h : st.1⁻¹ * σ.1 ∈ L := by
        have hc := (Subgroup.normal_subgroupOf_iff hLH).mp hN
          _ st.1⁻¹ (L.toSubgroup.inv_mem hpre)
            (H.toSubgroup.inv_mem st.2)
        convert hc using 1
        change st.1⁻¹ * σ.1 =
          st.1⁻¹ * (st.1 * σ.1⁻¹)⁻¹ * (st.1⁻¹)⁻¹
        group
      exact h
    have hsame := C.normClassValue_eq_of_same_coset_of_productLaw
      F hd_cont hd_surj v hc hnormal
      (relativeIndex_hasPrimeSupport hproP H L hLH) hmul
    have hF := DworkFiniteLift.ofPositiveRawDegree_formula
      P d hd_cont hd_surj hproP v hc H L hLH hnormal
      st n hn hraw S hSH hS pi hpi
    change (finiteDworkHom_of_productLaw D H L hLH hd_cont hd_surj v hc
      hnormal (relativeIndex_hasPrimeSupport hproP H L hLH) hmul)
        (QuotientGroup.mk σ) = QuotientGroup.mk (openNorm S H hSH pi)
    rw [← hq]
    exact hsame.trans hF




end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ReciprocityMulDistinctFields.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

set_option maxHeartbeats 1000000

/-- The finite maximal unramified intermediate subgroup generated by the
lower field and upper inertia. It is open because it contains the open lower
subgroup. -/
noncomputable def dworkUnramifiedHull
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) : OpenSubgroup G :=
  ⟨L.toSubgroup ⊔ (H.toSubgroup ⊓ D.degree.toMonoidHom.ker),
    Subgroup.isOpen_mono le_sup_left L.isOpen⟩

theorem dworkUnramifiedHull_lower_le
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) :
    L ≤ dworkUnramifiedHull D H L := by
  change L.toSubgroup ≤ L.toSubgroup ⊔
    (H.toSubgroup ⊓ D.degree.toMonoidHom.ker)
  exact le_sup_left

theorem dworkUnramifiedHull_le_upper
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G)
    (hLH : L ≤ H) : dworkUnramifiedHull D H L ≤ H := by
  change L.toSubgroup ⊔ (H.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ H.toSubgroup
  exact sup_le hLH inf_le_left

theorem dworkUnramifiedHull_upper_inertia
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) :
    H.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      (dworkUnramifiedHull D H L).toSubgroup := le_sup_right

/-- Adjoining upper inertia leaves the degree image unchanged. -/
theorem dworkUnramifiedHull_degreeImage
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) :
    (dworkUnramifiedHull D H L).toSubgroup.map D.degree.toMonoidHom =
      L.toSubgroup.map D.degree.toMonoidHom := by
  apply le_antisymm
  · rw [show (dworkUnramifiedHull D H L).toSubgroup =
        L.toSubgroup ⊔ (H.toSubgroup ⊓ D.degree.toMonoidHom.ker) from rfl,
      Subgroup.map_sup]
    apply sup_le le_rfl
    have hker : (H.toSubgroup ⊓ D.degree.toMonoidHom.ker).map
        D.degree.toMonoidHom ≤ ⊥ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hx.2
    exact hker.trans bot_le
  · exact Subgroup.map_mono (dworkUnramifiedHull_lower_le D H L)

theorem dworkUnramifiedHull_residueDegree
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) :
    D.residueDegree (dworkUnramifiedHull D H L).toSubgroup =
      D.residueDegree L.toSubgroup := by
  exact congrArg Subgroup.index (dworkUnramifiedHull_degreeImage D H L)

theorem dworkUnramifiedHull_normal
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G)
    (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal] :
    ((dworkUnramifiedHull D H L).toSubgroup.subgroupOf H.toSubgroup).Normal := by
  let I : Subgroup G := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  have hInormal : (I.subgroupOf H.toSubgroup).Normal := by
    apply (Subgroup.normal_subgroupOf_iff inf_le_left).2
    intro z t hz ht
    refine ⟨H.toSubgroup.mul_mem (H.toSubgroup.mul_mem ht hz.1)
      (H.toSubgroup.inv_mem ht), ?_⟩
    exact (inferInstance : D.degree.toMonoidHom.ker.Normal).conj_mem z hz.2 t
  have hsup : (L.toSubgroup.subgroupOf H.toSubgroup ⊔
      I.subgroupOf H.toSubgroup).Normal := inferInstance
  have hEq : ((dworkUnramifiedHull D H L).toSubgroup.subgroupOf H.toSubgroup) =
      L.toSubgroup.subgroupOf H.toSubgroup ⊔ I.subgroupOf H.toSubgroup := by
    simpa only [dworkUnramifiedHull, I] using
      (Subgroup.subgroupOf_sup hLH (inf_le_left : I ≤ H.toSubgroup))
  rw [hEq]
  exact hsup

/-- The alternating product of the three corrected prime norms is a unit
at the upper field. This is the valuation input to unramified descent. -/
theorem dwork_product_norm_ratio_is_unit
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    let F₃ := F₁.mul F₂
    (v.toPValuation hd_surj).valuation H
      ((openNorm (F₃.fixedField hd_cont hd_surj) H
          (F₃.fixedField_le hd_cont hd_surj)
          (F₃.targetPrime hd_cont hd_surj v))⁻¹ *
        (openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) *
        openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v))) = 1 := by
  let F₃ := F₁.mul F₂
  let r₁ := openNorm (F₁.fixedField hd_cont hd_surj) H
    (F₁.fixedField_le hd_cont hd_surj) (F₁.targetPrime hd_cont hd_surj v)
  let r₂ := openNorm (F₂.fixedField hd_cont hd_surj) H
    (F₂.fixedField_le hd_cont hd_surj) (F₂.targetPrime hd_cont hd_surj v)
  let r₃ := openNorm (F₃.fixedField hd_cont hd_surj) H
    (F₃.fixedField_le hd_cont hd_surj) (F₃.targetPrime hd_cont hd_surj v)
  change (v.toPValuation hd_surj).valuation H (r₃⁻¹ * (r₁ * r₂)) = 1
  apply zp_pow_injective (D.residueDegree_open_ne_zero H)
  rw [map_mul, map_inv, map_mul]
  simp only [mul_pow, inv_pow, one_pow]
  have hv₁ := actual_normalizedHom_openNorm_pow v hd_surj
    (F₁.fixedField hd_cont hd_surj) H (F₁.fixedField_le hd_cont hd_surj)
    (F₁.targetPrime hd_cont hd_surj v)
  have hv₂ := actual_normalizedHom_openNorm_pow v hd_surj
    (F₂.fixedField hd_cont hd_surj) H (F₂.fixedField_le hd_cont hd_surj)
    (F₂.targetPrime hd_cont hd_surj v)
  have hv₃ := actual_normalizedHom_openNorm_pow v hd_surj
    (F₃.fixedField hd_cont hd_surj) H (F₃.fixedField_le hd_cont hd_surj)
    (F₃.targetPrime hd_cont hd_surj v)
  change ((v.normalizedHom hd_surj H r₃) ^ residueDegree D.degree.toMonoidHom H)⁻¹ *
    ((v.normalizedHom hd_surj H r₁) ^ residueDegree D.degree.toMonoidHom H *
      (v.normalizedHom hd_surj H r₂) ^ residueDegree D.degree.toMonoidHom H) = 1
  rw [show r₁ = openNorm (F₁.fixedField hd_cont hd_surj) H
      (F₁.fixedField_le hd_cont hd_surj) (F₁.targetPrime hd_cont hd_surj v) from rfl,
    show r₂ = openNorm (F₂.fixedField hd_cont hd_surj) H
      (F₂.fixedField_le hd_cont hd_surj) (F₂.targetPrime hd_cont hd_surj v) from rfl,
    show r₃ = openNorm (F₃.fixedField hd_cont hd_surj) H
      (F₃.fixedField_le hd_cont hd_surj) (F₃.targetPrime hd_cont hd_surj v) from rfl,
    hv₁, hv₂, hv₃]
  change ((((v.toPValuation hd_surj).valuation
      (F₃.fixedField hd_cont hd_surj)
      (F₃.targetPrime hd_cont hd_surj v)) ^
        D.residueDegree (F₃.fixedField hd_cont hd_surj).toSubgroup)⁻¹ *
    (((v.toPValuation hd_surj).valuation
      (F₁.fixedField hd_cont hd_surj)
      (F₁.targetPrime hd_cont hd_surj v)) ^
        D.residueDegree (F₁.fixedField hd_cont hd_surj).toSubgroup *
      ((v.toPValuation hd_surj).valuation
      (F₂.fixedField hd_cont hd_surj)
      (F₂.targetPrime hd_cont hd_surj v)) ^
        D.residueDegree (F₂.fixedField hd_cont hd_surj).toSubgroup)) = 1
  rw [F₁.targetPrime_valuation hd_cont hd_surj v,
    F₂.targetPrime_valuation hd_cont hd_surj v,
    F₃.targetPrime_valuation hd_cont hd_surj v]
  rw [DworkFiniteLift.mul_lift, Subgroup.coe_mul, map_mul]
  simp

/-- The distinct-field norm ratio descends through the maximal unramified
intermediate subgroup. The remaining ramified calculation must show the
resulting unit at that subgroup is a norm from `L`. -/
theorem dwork_product_ratio_unramified_preimage
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    let T := dworkUnramifiedHull D H L
    ∃ w : Fixed (A := A) T,
      (v.toPValuation hd_surj).valuation T w = 1 ∧
      openNorm T H (dworkUnramifiedHull_le_upper D H L hLH) w =
        (openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
            ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
            ((F₁.mul F₂).targetPrime hd_cont hd_surj v))⁻¹ *
          (openNorm (F₁.fixedField hd_cont hd_surj) H
            (F₁.fixedField_le hd_cont hd_surj)
            (F₁.targetPrime hd_cont hd_surj v) *
           openNorm (F₂.fixedField hd_cont hd_surj) H
            (F₂.fixedField_le hd_cont hd_surj)
            (F₂.targetPrime hd_cont hd_surj v)) := by
  let T := dworkUnramifiedHull D H L
  let hTH := dworkUnramifiedHull_le_upper D H L hLH
  let u : Fixed (A := A) H :=
    (openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
        ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
        ((F₁.mul F₂).targetPrime hd_cont hd_surj v))⁻¹ *
      (openNorm (F₁.fixedField hd_cont hd_surj) H
        (F₁.fixedField_le hd_cont hd_surj)
        (F₁.targetPrime hd_cont hd_surj v) *
       openNorm (F₂.fixedField hd_cont hd_surj) H
        (F₂.fixedField_le hd_cont hd_surj)
        (F₂.targetPrime hd_cont hd_surj v))
  have hu : (v.toPValuation hd_surj).valuation H u = 1 :=
    dwork_product_norm_ratio_is_unit D hd_cont hd_surj v H L hLH F₁ F₂
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius H
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom H : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  have hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T := by
    intro g hg x hx
    exact (Subgroup.normal_subgroupOf_iff hTH).mp
      (dworkUnramifiedHull_normal D H L hLH) x g hx hg
  obtain ⟨w, hwunit, hwnorm⟩ :=
    (hc H T hTH hnormal (dworkUnramifiedHull_upper_inertia D H L)
      st hst').1 u hu
  exact ⟨w, hwunit, hwnorm⟩

/-- Two unit preimages under the unramified norm differ by an arithmetic
Frobenius coboundary. This is the actual norm-one half of the supplied unit
cohomology condition at the finite intermediate subgroup. -/
theorem dworkUnramifiedHull_unit_preimages_coboundary
    (D : DegreeData G (ZP P))
    (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (w₁ w₂ : Fixed (A := A) (dworkUnramifiedHull D H L))
    (hw₁ : (v.toPValuation hd_surj).valuation
      (dworkUnramifiedHull D H L) w₁ = 1)
    (hw₂ : (v.toPValuation hd_surj).valuation
      (dworkUnramifiedHull D H L) w₂ = 1)
    (hnorm : openNorm (dworkUnramifiedHull D H L) H
        (dworkUnramifiedHull_le_upper D H L hLH) w₁ =
      openNorm (dworkUnramifiedHull D H L) H
        (dworkUnramifiedHull_le_upper D H L hLH) w₂) :
    ∃ st : H, D.degree.toMonoidHom st.1 =
        Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom H : ZP P) ∧
      ∃ a : Fixed (A := A) (dworkUnramifiedHull D H L),
        (v.toPValuation hd_surj).valuation
          (dworkUnramifiedHull D H L) a = 1 ∧
        ((w₁ * w₂⁻¹ : Fixed (A := A) (dworkUnramifiedHull D H L)) : A) =
          (st : G) • (a : A) * (a : A)⁻¹ := by
  let T := dworkUnramifiedHull D H L
  let hTH := dworkUnramifiedHull_le_upper D H L hLH
  have hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T := by
    intro g hg x hx
    exact (Subgroup.normal_subgroupOf_iff hTH).mp
      (dworkUnramifiedHull_normal D H L hLH) x g hx hg
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius H
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom H : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  let z : Fixed (A := A) T := w₁ * w₂⁻¹
  have hzunit : (v.toPValuation hd_surj).valuation T z = 1 := by
    dsimp only [z]
    rw [map_mul, map_inv]
    rw [hw₁, hw₂]
    simp
  have hznorm : openNorm T H hTH z = 1 := by
    dsimp only [z]
    rw [map_mul, map_inv]
    have hnorm' : openNorm T H hTH w₁ = openNorm T H hTH w₂ := hnorm
    rw [hnorm']
    exact mul_inv_cancel _
  obtain ⟨a, ha, hrelation⟩ :=
    (hc H T hTH hnormal (dworkUnramifiedHull_upper_inertia D H L)
      st hst').2 z hzunit hznorm
  exact ⟨st, hst', a, ha, hrelation⟩

/-- The concrete finite norm relation needed at each pair of positive lifts.
This records the corrected target primes and the actual fixed fields; no
multiplicativity or reciprocity property is assumed. -/
def HasDworkFiniteNormRelation
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) : Prop :=
  ∀ {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂),
    let F₃ := F₁.mul F₂
    (openNorm (F₃.fixedField hd_cont hd_surj) H
        (F₃.fixedField_le hd_cont hd_surj)
        (F₃.targetPrime hd_cont hd_surj v))⁻¹ *
      (openNorm (F₁.fixedField hd_cont hd_surj) H
        (F₁.fixedField_le hd_cont hd_surj)
        (F₁.targetPrime hd_cont hd_surj v) *
      openNorm (F₂.fixedField hd_cont hd_surj) H
        (F₂.fixedField_le hd_cont hd_surj)
        (F₂.targetPrime hd_cont hd_surj v)) ∈
      (openNorm L H hLH).range

theorem hasFiniteDworkProductLaw_of_normRelation
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hrel : HasDworkFiniteNormRelation D H L hLH hd_cont hd_surj v) :
    HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v := by
  intro q₁ q₂ F₁ F₂
  let F₃ := F₁.mul F₂
  exact dwork_normClass_mul_of_finite_norm_relation D hd_cont hd_surj v H L hLH
    F₁ F₂ F₃ (hrel F₁ F₂)

/-- The ramified correction endpoint: once the unit preimage at the
unramified hull comes from `L`, norm transitivity supplies the finite
product relation. -/
theorem hasFiniteDworkProductLaw_of_hullUnitNorm
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hcorrect : ∀ {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
      (F₁ : DworkFiniteLift D H L hLH q₁)
      (F₂ : DworkFiniteLift D H L hLH q₂),
      ∃ w : Fixed (A := A) L,
        (v.toPValuation hd_surj).valuation (dworkUnramifiedHull D H L)
          (openNorm L (dworkUnramifiedHull D H L)
            (dworkUnramifiedHull_lower_le D H L) w) = 1 ∧
        openNorm (dworkUnramifiedHull D H L) H
          (dworkUnramifiedHull_le_upper D H L hLH)
          (openNorm L (dworkUnramifiedHull D H L)
            (dworkUnramifiedHull_lower_le D H L) w) =
          (openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
              ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
              ((F₁.mul F₂).targetPrime hd_cont hd_surj v))⁻¹ *
            (openNorm (F₁.fixedField hd_cont hd_surj) H
              (F₁.fixedField_le hd_cont hd_surj)
              (F₁.targetPrime hd_cont hd_surj v) *
             openNorm (F₂.fixedField hd_cont hd_surj) H
              (F₂.fixedField_le hd_cont hd_surj)
              (F₂.targetPrime hd_cont hd_surj v))) :
    HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v := by
  apply hasFiniteDworkProductLaw_of_normRelation D H L hLH hd_cont hd_surj v
  intro q₁ q₂ F₁ F₂
  obtain ⟨w, _, hw⟩ := hcorrect F₁ F₂
  refine ⟨w, ?_⟩
  rw [← hw]
  exact (actual_openNorm_trans_apply L (dworkUnramifiedHull D H L) H
    (dworkUnramifiedHull_lower_le D H L)
    (dworkUnramifiedHull_le_upper D H L hLH) w).symm

/-- For an unramified lower extension, unit cohomology applies directly to
the alternating norm ratio, even when the three fixed fields differ. -/
theorem hasFiniteDworkProductLaw_of_unramified_lower
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hunram : H.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup) :
    HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v := by
  apply hasFiniteDworkProductLaw_of_normRelation D H L hLH hd_cont hd_surj v
  intro q₁ q₂ F₁ F₂
  let F₃ := F₁.mul F₂
  let u : Fixed (A := A) H :=
    (openNorm (F₃.fixedField hd_cont hd_surj) H
        (F₃.fixedField_le hd_cont hd_surj)
        (F₃.targetPrime hd_cont hd_surj v))⁻¹ *
      (openNorm (F₁.fixedField hd_cont hd_surj) H
        (F₁.fixedField_le hd_cont hd_surj)
        (F₁.targetPrime hd_cont hd_surj v) *
       openNorm (F₂.fixedField hd_cont hd_surj) H
        (F₂.fixedField_le hd_cont hd_surj)
        (F₂.targetPrime hd_cont hd_surj v))
  have hu : (v.toPValuation hd_surj).valuation H u = 1 :=
    dwork_product_norm_ratio_is_unit D hd_cont hd_surj v H L hLH F₁ F₂
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius H
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom H : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  obtain ⟨w, _, hw⟩ := (hc H L hLH hnormal hunram st hst').1 u hu
  exact ⟨w, hw⟩


theorem dworkUnramifiedHull_eq_lower_of_unramified
    (D : DegreeData G (ZP P)) (H L : OpenSubgroup G)
    (hunram : H.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup) :
    dworkUnramifiedHull D H L = L := by
  apply OpenSubgroup.ext
  intro x
  have hEq : L.toSubgroup ⊔ (H.toSubgroup ⊓ D.degree.toMonoidHom.ker) =
      L.toSubgroup := sup_eq_left.mpr hunram
  change x ∈ L.toSubgroup ⊔ (H.toSubgroup ⊓ D.degree.toMonoidHom.ker) ↔
    x ∈ L.toSubgroup
  rw [hEq]





end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from Common/ClassField/UnramifiedExtension.lean. -/
section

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

end

/- Inlined from .workspace/tmp/NT0301UniversalUnitSupport.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- A finite-stage fixed element viewed at a smaller open subgroup. -/
def actualFixedInclusion (S H : OpenSubgroup G) (hSH : S ≤ H) :
    Fixed (A := A) H →* Fixed (A := A) S where
  toFun a := ⟨a.1, fun s => a.2 ⟨s.1, hSH s.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem actualFixedInclusion_coe (S H : OpenSubgroup G)
    (hSH : S ≤ H) (a : Fixed (A := A) H) :
    ((actualFixedInclusion S H hSH a : Fixed (A := A) S) : A) = a := rfl

/-- Unit support survives passage to a smaller finite field stage. -/
theorem actual_normalizedHom_fixedInclusion_eq_one
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (S H : OpenSubgroup G) (hSH : S ≤ H)
    (a : Fixed (A := A) H)
    (ha : v.normalizedHom hd H a = 1) :
    v.normalizedHom hd S (actualFixedInclusion S H hSH a) = 1 := by
  apply zp_pow_injective (residueDegree_ne_zero hd S)
  change (v.normalizedValue S (actualFixedInclusion S H hSH a)) ^
      residueDegree d S = 1 ^ residueDegree d S
  rw [v.normalizedValue_spec]
  have hnorm : openNorm S ⊤ le_top (actualFixedInclusion S H hSH a) =
      (openNorm H ⊤ le_top a) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index := by
    calc
      openNorm S ⊤ le_top (actualFixedInclusion S H hSH a) =
          openNorm H ⊤ le_top
            (openNorm S H hSH (actualFixedInclusion S H hSH a)) :=
        (actual_openNorm_trans_apply S H ⊤ hSH le_top
          (actualFixedInclusion S H hSH a)).symm
      _ = _ := by
        rw [show openNorm S H hSH (actualFixedInclusion S H hSH a) =
          a ^ (S.toSubgroup.subgroupOf H.toSubgroup).index from
          actual_openNorm_fixed_power H S hSH a, map_pow]
  rw [hnorm, map_pow]
  have hv : v.valuation (openNorm H ⊤ le_top a) = 1 := by
    have h := v.normalizedValue_spec H a
    change v.normalizedValue H a = 1 at ha
    rw [ha] at h
    simpa using h.symm
  simp [hv]

/-- Actual units in the maximal unramified extension, represented at some
finite open subgroup. -/
noncomputable def actualInfiniteUnitSubgroup
    (v : BasePValuation (A := A) P d) (hd : Function.Surjective d)
    (H : OpenSubgroup G) :
    Subgroup (fixedSubgroup G A (unramifiedSubgroup d H)) where
  carrier := {y | IsUnramifiedUnit d v hd H y}
  one_mem' := by
    refine ⟨H, le_refl H, inf_le_left, 1, rfl, ?_⟩
    exact map_one _
  mul_mem' := by
    intro y z hy hz
    obtain ⟨S, hSH, hES, a, ha, hunitA⟩ := hy
    obtain ⟨T, hTH, hET, b, hb, hunitB⟩ := hz
    let W : OpenSubgroup G := S ⊓ T
    have hWS : W ≤ S := inf_le_left
    have hWT : W ≤ T := inf_le_right
    let aW := actualFixedInclusion W S hWS a
    let bW := actualFixedInclusion W T hWT b
    refine ⟨W, (inf_le_left : W ≤ S).trans hSH, ?_, aW * bW, ?_, ?_⟩
    · intro x hx
      exact ⟨hES hx, hET hx⟩
    · change ((aW * bW : Fixed (A := A) W) : A) = (y * z : A)
      change (a : A) * (b : A) = (y : A) * (z : A)
      rw [ha, hb]
    · rw [map_mul,
        actual_normalizedHom_fixedInclusion_eq_one hd v W S hWS a hunitA,
        actual_normalizedHom_fixedInclusion_eq_one hd v W T hWT b hunitB]
      exact one_mul 1
  inv_mem' := by
    intro y hy
    obtain ⟨S, hSH, hES, a, ha, hunitA⟩ := hy
    refine ⟨S, hSH, hES, a⁻¹, ?_, ?_⟩
    · change (a : A)⁻¹ = (y : A)⁻¹
      rw [ha]
    · rw [map_inv, hunitA, inv_one]

/-- The action of an upper automorphism on a normal finite fixed field. -/
def actualFixedAction (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) : Fixed (A := A) T →* Fixed (A := A) T where
  toFun a := ⟨(g : G) • (a : A), by
    intro t
    have hginv : (g : G)⁻¹ ∈ H := H.inv_mem g.2
    have ht : (g : G)⁻¹ * (t : G) * (g : G) ∈ T := by
      simpa only [inv_inv] using hnormal _ hginv _ t.2
    have ha := a.2 ⟨_, ht⟩
    calc
      (t : G) • ((g : G) • (a : A)) =
          (g : G) • (((g : G)⁻¹ * (t : G) * (g : G)) • (a : A)) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
      _ = (g : G) • (a : A) := by rw [ha]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp [smul_mul']

@[simp] theorem actualFixedAction_coe
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) (a : Fixed (A := A) T) :
    ((actualFixedAction H T hTH hnormal g a : Fixed (A := A) T) : A) =
      (g : G) • (a : A) := rfl

theorem actual_openNorm_fixedAction
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) (a : Fixed (A := A) T) :
    openNorm T H hTH (actualFixedAction H T hTH hnormal g a) =
      openNorm T H hTH a := by
  letI : (T.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hTH).mpr (by
      intro x g hx hg
      exact hnormal g hg x hx)
  letI : Finite (H.toSubgroup ⧸
      T.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (T.isOpen.preimage continuous_subtype_val)
  letI : Fintype (H.toSubgroup ⧸
      T.toSubgroup.subgroupOf H.toSubgroup) := Fintype.ofFinite _
  apply Subtype.ext
  change normValue G A H.toSubgroup T.toSubgroup hTH
      (actualFixedAction H T hTH hnormal g a) =
    normValue G A H.toSubgroup T.toSubgroup hTH a
  unfold normValue
  have hterm (q : H.toSubgroup ⧸ T.toSubgroup.subgroupOf H.toSubgroup) :
      cosetAction G A H.toSubgroup T.toSubgroup hTH
        (actualFixedAction H T hTH hnormal g a) q =
      cosetAction G A H.toSubgroup T.toSubgroup hTH a
        ((Equiv.mulRight (QuotientGroup.mk g)) q) := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (x : G) • ((g : G) • (a : A)) =
        ((x : G) * (g : G)) • (a : A)
      exact (mul_smul _ _ _).symm
  simp_rw [hterm]
  exact (Equiv.mulRight (QuotientGroup.mk g)).prod_comp
    Finset.univ (cosetAction G A H.toSubgroup T.toSubgroup hTH a)
    (by simp)

theorem actual_normalizedHom_fixedAction
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) (a : Fixed (A := A) T) :
    v.normalizedHom hd T (actualFixedAction H T hTH hnormal g a) =
      v.normalizedHom hd T a := by
  apply zp_pow_injective (residueDegree_ne_zero hd T)
  have hact := actual_normalizedHom_openNorm_pow v hd T H hTH
    (actualFixedAction H T hTH hnormal g a)
  have ha := actual_normalizedHom_openNorm_pow v hd T H hTH a
  change (v.normalizedHom hd T (actualFixedAction H T hTH hnormal g a)) ^
      residueDegree d T = (v.normalizedHom hd T a) ^ residueDegree d T
  calc
    _ = (v.normalizedHom hd H
          (openNorm T H hTH (actualFixedAction H T hTH hnormal g a))) ^
        residueDegree d H := hact.symm
    _ = (v.normalizedHom hd H (openNorm T H hTH a)) ^
        residueDegree d H := by rw [actual_openNorm_fixedAction]
    _ = _ := ha

noncomputable def actualFiniteUnitSubgroup
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (T : OpenSubgroup G) : Subgroup (Fixed (A := A) T) :=
  (v.normalizedHom hd T).ker

noncomputable def actualFiniteUnitAction
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) : actualFiniteUnitSubgroup hd v T →*
      actualFiniteUnitSubgroup hd v T where
  toFun a := ⟨actualFixedAction H T hTH hnormal g a.1, by
    change v.normalizedHom hd T
      (actualFixedAction H T hTH hnormal g a.1) = 1
    rw [actual_normalizedHom_fixedAction hd v H T hTH hnormal g a.1]
    exact a.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp

noncomputable def actualFiniteUnitNorm
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H T : OpenSubgroup G) (hTH : T ≤ H) :
    actualFiniteUnitSubgroup hd v T →*
      actualFiniteUnitSubgroup hd v H where
  toFun a := ⟨openNorm T H hTH a.1, by
    change v.normalizedHom hd H (openNorm T H hTH a.1) = 1
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    change (v.normalizedHom hd H (openNorm T H hTH a.1)) ^
      residueDegree d H = 1 ^ residueDegree d H
    rw [actual_normalizedHom_openNorm_pow v hd T H hTH a.1]
    have ha : v.normalizedHom hd T a.1 = 1 := a.2
    rw [ha]
    simp⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp

theorem actualFiniteUnitNorm_surjective_of_unramified
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd))
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (hunram : H.toSubgroup ⊓ d.ker ≤ T.toSubgroup)
    (st : H) (hst : d st =
      Multiplicative.ofAdd (residueDegree d H : ZP P)) :
    Function.Surjective (actualFiniteUnitNorm hd v H T hTH) := by
  intro u
  obtain ⟨w, hw, hnorm⟩ :=
    (hc H T hTH hnormal hunram st hst).1 u.1 u.2
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  exact hnorm

theorem actualFiniteUnitNorm_one_coboundary_of_unramified
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (hc : UnitCohomologyVanishes d (v.toPValuation hd))
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (hunram : H.toSubgroup ⊓ d.ker ≤ T.toSubgroup)
    (st : H) (hst : d st =
      Multiplicative.ofAdd (residueDegree d H : ZP P))
    (w : actualFiniteUnitSubgroup hd v T)
    (hw : actualFiniteUnitNorm hd v H T hTH w = 1) :
    ∃ a : actualFiniteUnitSubgroup hd v T,
      w = actualFiniteUnitAction hd v H T hTH hnormal st a * a⁻¹ := by
  have hwnorm : openNorm T H hTH w.1 = 1 := by
    exact congrArg Subtype.val hw
  obtain ⟨a, ha, hrel⟩ :=
    (hc H T hTH hnormal hunram st hst).2 w.1 w.2 hwnorm
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hrel

theorem actualFiniteUnitNorm_range_mono_of_le
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (M L H : OpenSubgroup G) (hML : M ≤ L) (hLH : L ≤ H) :
    (actualFiniteUnitNorm hd v H M (hML.trans hLH)).range ≤
      (actualFiniteUnitNorm hd v H L hLH).range := by
  intro a ha
  obtain ⟨w, rfl⟩ := ha
  refine ⟨actualFiniteUnitNorm hd v L M hML w, ?_⟩
  apply Subtype.ext
  exact actual_openNorm_trans_apply M L H hML hLH w.1

/-- The actual universal unit norm range over all finite open levels. -/
noncomputable def actualUniversalUnitNormSubgroup
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H : OpenSubgroup G) : Subgroup (actualFiniteUnitSubgroup hd v H) :=
  ⨅ L : {L : OpenSubgroup G // L ≤ H},
    (actualFiniteUnitNorm hd v H L.1 L.2).range

theorem actualUniversalUnitNormSubgroup_mem_iff
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H : OpenSubgroup G) (u : actualFiniteUnitSubgroup hd v H) :
    u ∈ actualUniversalUnitNormSubgroup hd v H ↔
      ∀ L : {L : OpenSubgroup G // L ≤ H},
        u ∈ (actualFiniteUnitNorm hd v H L.1 L.2).range := by
  simp [actualUniversalUnitNormSubgroup]

theorem actualUniversalUnitNormSubgroup_mem_openNorm_range
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (u : actualFiniteUnitSubgroup hd v H)
    (hu : u ∈ actualUniversalUnitNormSubgroup hd v H) :
    (u.1 : Fixed (A := A) H) ∈ (openNorm L H hLH).range := by
  obtain ⟨w, hw⟩ :=
    (actualUniversalUnitNormSubgroup_mem_iff hd v H u).mp hu ⟨L, hLH⟩
  exact ⟨w.1, congrArg Subtype.val hw⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalUnitStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- A finite support containing upper inertia has a normal finite
refinement that still contains upper inertia. -/
noncomputable def actualNormalUnramifiedRefinement
    (H S : OpenSubgroup G) (hSH : S ≤ H) : OpenSubgroup G := by
  let B : Subgroup H := S.toSubgroup.subgroupOf H.toSubgroup
  let C : Subgroup H := B.normalCore
  letI : IsTopologicalGroup H :=
    (inferInstance : IsTopologicalGroup H.toSubgroup)
  letI : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  letI : Finite (H.toSubgroup ⧸ B) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup B H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  letI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hBclosed : IsClosed (B : Set H) :=
    (S.isClosed).preimage continuous_subtype_val
  have hCopen : IsOpen (C : Set H) :=
    C.isOpen_of_isClosed_of_finiteIndex (B.normalCore_isClosed hBclosed)
  exact ⟨C.map H.toSubgroup.subtype,
    by simpa only [Subgroup.coe_map] using
      H.isOpen.isOpenMap_subtype_val C hCopen⟩

theorem actualNormalUnramifiedRefinement_le
    (H S : OpenSubgroup G) (hSH : S ≤ H) :
    actualNormalUnramifiedRefinement H S hSH ≤ S := by
  intro x hx
  change x ∈
    ((S.toSubgroup.subgroupOf H.toSubgroup).normalCore.map
      H.toSubgroup.subtype) at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact (Subgroup.normalCore_le
    (S.toSubgroup.subgroupOf H.toSubgroup)) hk

theorem actualNormalUnramifiedRefinement_le_upper
    (H S : OpenSubgroup G) (hSH : S ≤ H) :
    actualNormalUnramifiedRefinement H S hSH ≤ H := by
  exact (actualNormalUnramifiedRefinement_le H S hSH).trans hSH

theorem actualNormalUnramifiedRefinement_normal
    (H S : OpenSubgroup G) (hSH : S ≤ H) :
    ∀ g ∈ H, ∀ x ∈ actualNormalUnramifiedRefinement H S hSH,
      g * x * g⁻¹ ∈ actualNormalUnramifiedRefinement H S hSH := by
  intro g hg x hx
  change x ∈
    ((S.toSubgroup.subgroupOf H.toSubgroup).normalCore.map
      H.toSubgroup.subtype) at hx
  obtain ⟨k, hk, rfl⟩ := hx
  change g * (k : G) * g⁻¹ ∈
    ((S.toSubgroup.subgroupOf H.toSubgroup).normalCore.map
      H.toSubgroup.subtype)
  refine ⟨⟨g * (k : G) * g⁻¹,
    H.toSubgroup.mul_mem (H.toSubgroup.mul_mem hg k.2)
      (H.toSubgroup.inv_mem hg)⟩, ?_, rfl⟩
  exact (inferInstance :
    (S.toSubgroup.subgroupOf H.toSubgroup).normalCore.Normal).conj_mem
      k hk ⟨g, hg⟩

theorem actualNormalUnramifiedRefinement_contains_normal
    (H S : OpenSubgroup G) (hSH : S ≤ H)
    (E : Subgroup G) (hEH : E ≤ H.toSubgroup) (hES : E ≤ S.toSubgroup)
    (hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E) :
    E ≤ (actualNormalUnramifiedRefinement H S hSH).toSubgroup := by
  let B : Subgroup H := S.toSubgroup.subgroupOf H.toSubgroup
  let EH : Subgroup H := E.subgroupOf H.toSubgroup
  have hEB : EH ≤ B := by
    intro x hx
    exact hES hx
  have hNormal : EH.Normal := by
    apply (Subgroup.normal_subgroupOf_iff hEH).mpr
    intro x g hx hg
    exact hEN g hg x hx
  have hcore : EH ≤ B.normalCore :=
    Subgroup.normal_le_normalCore.mpr hEB
  intro x hx
  change x ∈ B.normalCore.map H.toSubgroup.subtype
  refine ⟨⟨x, hEH hx⟩, hcore hx, rfl⟩

theorem actualNormalUnramifiedRefinement_contains_inertia
    (H S : OpenSubgroup G) (hSH : S ≤ H)
    (hIS : unramifiedSubgroup d H ≤ S.toSubgroup) :
    unramifiedSubgroup d H ≤
      (actualNormalUnramifiedRefinement H S hSH).toSubgroup := by
  apply actualNormalUnramifiedRefinement_contains_normal H S hSH
    (unramifiedSubgroup d H) inf_le_left hIS
  intro g hg x hx
  refine ⟨H.toSubgroup.mul_mem
    (H.toSubgroup.mul_mem hg hx.1) (H.toSubgroup.inv_mem hg), ?_⟩
  change d (g * x * g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hx.2]
  simp

def actualUnramifiedFixedAction
    (H : OpenSubgroup G) (g : H) :
    fixedSubgroup G A (unramifiedSubgroup d H) →*
      fixedSubgroup G A (unramifiedSubgroup d H) where
  toFun y := ⟨(g : G) • (y : A), by
    intro e
    have hginv : (g : G)⁻¹ ∈ H := H.inv_mem g.2
    have he : (g : G)⁻¹ * (e : G) * (g : G) ∈
        unramifiedSubgroup d H := by
      refine ⟨H.toSubgroup.mul_mem
        (H.toSubgroup.mul_mem hginv e.2.1) g.2, ?_⟩
      change d ((g : G)⁻¹ * (e : G) * (g : G)) = 1
      rw [map_mul, map_mul, map_inv, e.2.2]
      simp
    have hy := y.2 ⟨_, he⟩
    calc
      (e : G) • ((g : G) • (y : A)) =
          (g : G) • (((g : G)⁻¹ * (e : G) * (g : G)) • (y : A)) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
      _ = (g : G) • (y : A) := by rw [hy]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' y z := by apply Subtype.ext; simp [smul_mul']

def actualNormalFixedAction
    (H : OpenSubgroup G) (E : Subgroup G) (hEH : E ≤ H.toSubgroup)
    (hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E)
    (g : H) : fixedSubgroup G A E →* fixedSubgroup G A E where
  toFun y := ⟨(g : G) • (y : A), by
    intro e
    have he : (g : G)⁻¹ * (e : G) * (g : G) ∈ E := by
      simpa only [inv_inv] using
        hEN _ (H.inv_mem g.2) _ e.2
    have hy := y.2 ⟨_, he⟩
    calc
      (e : G) • ((g : G) • (y : A)) =
          (g : G) • (((g : G)⁻¹ * (e : G) * (g : G)) • (y : A)) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
      _ = (g : G) • (y : A) := by rw [hy]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' y z := by apply Subtype.ext; simp [smul_mul']

theorem actualInfiniteUnitAction_mem
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H : OpenSubgroup G) (g : H)
    (y : fixedSubgroup G A (unramifiedSubgroup d H))
    (hy : y ∈ actualInfiniteUnitSubgroup v hd H) :
    actualUnramifiedFixedAction (d := d) (A := A) H g y ∈
      actualInfiniteUnitSubgroup v hd H := by
  obtain ⟨S, hSH, hES, u, hu, hunit⟩ := hy
  let N := actualNormalUnramifiedRefinement H S hSH
  let hNS := actualNormalUnramifiedRefinement_le H S hSH
  let hNH := actualNormalUnramifiedRefinement_le_upper H S hSH
  let hnormal := actualNormalUnramifiedRefinement_normal H S hSH
  let uN := actualFixedInclusion N S hNS u
  have huN : v.normalizedHom hd N uN = 1 :=
    actual_normalizedHom_fixedInclusion_eq_one hd v N S hNS u hunit
  let guN := actualFixedAction H N hNH hnormal g uN
  refine ⟨N, hNH,
    actualNormalUnramifiedRefinement_contains_inertia H S hSH hES,
    guN, ?_, ?_⟩
  · change (g : G) • (u : A) = (g : G) • (y : A)
    rw [hu]
  · exact (actual_normalizedHom_fixedAction hd v H N hNH hnormal g uN).trans huN

theorem actualInfiniteUnitAction_mem_lowerInertia
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnormalL : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (g : H)
    (y : fixedSubgroup G A (unramifiedSubgroup d L))
    (hy : IsUnramifiedUnit d v hd L y) :
    let E := unramifiedSubgroup d L
    let hEH : E ≤ H.toSubgroup := (inf_le_left : E ≤ L.toSubgroup).trans hLH
    let hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E := by
      intro g hg x hx
      refine ⟨hnormalL g hg x hx.1, ?_⟩
      change d (g * x * g⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hx.2]
      simp
    IsUnramifiedUnit d v hd L
      (actualNormalFixedAction H E hEH hEN g y) := by
  dsimp only
  obtain ⟨S, hSL, hES, u, hu, hunit⟩ := hy
  let hSH : S ≤ H := hSL.trans hLH
  let E := unramifiedSubgroup d L
  let hEH : E ≤ H.toSubgroup := (inf_le_left : E ≤ L.toSubgroup).trans hLH
  let hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E := by
    intro g hg x hx
    refine ⟨hnormalL g hg x hx.1, ?_⟩
    change d (g * x * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx.2]
    simp
  let N := actualNormalUnramifiedRefinement H S hSH
  let hNS := actualNormalUnramifiedRefinement_le H S hSH
  let hNH := actualNormalUnramifiedRefinement_le_upper H S hSH
  let hnormal := actualNormalUnramifiedRefinement_normal H S hSH
  let uN := actualFixedInclusion N S hNS u
  have huN : v.normalizedHom hd N uN = 1 :=
    actual_normalizedHom_fixedInclusion_eq_one hd v N S hNS u hunit
  let guN := actualFixedAction H N hNH hnormal g uN
  refine ⟨N, hNS.trans hSL,
    actualNormalUnramifiedRefinement_contains_normal H S hSH E hEH hES hEN,
    guN, ?_, ?_⟩
  · change (g : G) • (u : A) = (g : G) • (y : A)
    rw [hu]
  · exact (actual_normalizedHom_fixedAction hd v H N hNH hnormal g uN).trans huN

theorem actualUnramifiedNorm_mem_infiniteUnit
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnormalL : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (y : fixedSubgroup G A (unramifiedSubgroup d L))
    (hy : IsUnramifiedUnit d v hd L y) :
    let z : fixedSubgroup G A (unramifiedSubgroup d L) :=
      ⟨(unramifiedNorm (A := A) d L H hLH y : A), by
        intro e
        exact (unramifiedNorm (A := A) d L H hLH y).2
          ⟨e.1, unramifiedSubgroup_mono d hLH e.2⟩⟩
    IsUnramifiedUnit d v hd L z := by
  let E := unramifiedSubgroup d L
  let I := unramifiedSubgroup d H
  let hEH : E ≤ H.toSubgroup := (inf_le_left : E ≤ L.toSubgroup).trans hLH
  let hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E := by
    intro g hg x hx
    refine ⟨hnormalL g hg x hx.1, ?_⟩
    change d (g * x * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx.2]
    simp
  letI : Finite (I ⧸ E.subgroupOf I) := unramified_quotient_finite d L H
  letI : Fintype (I ⧸ E.subgroupOf I) := Fintype.ofFinite _
  let f (q : I ⧸ E.subgroupOf I) : fixedSubgroup G A E :=
    actualNormalFixedAction H E hEH hEN
      ⟨(Quotient.out q : I).1, (Quotient.out q : I).2.1⟩ y
  have hf (q : I ⧸ E.subgroupOf I) :
      f q ∈ actualInfiniteUnitSubgroup v hd L := by
    exact actualInfiniteUnitAction_mem_lowerInertia hd v H L hLH hnormalL
      ⟨(Quotient.out q : I).1, (Quotient.out q : I).2.1⟩ y hy
  have hprod : (∏ q : I ⧸ E.subgroupOf I, f q) ∈
      actualInfiniteUnitSubgroup v hd L :=
    Subgroup.prod_mem _ (fun q _ => hf q)
  have heq : (⟨(unramifiedNorm (A := A) d L H hLH y : A), by
        intro e
        exact (unramifiedNorm (A := A) d L H hLH y).2
          ⟨e.1, unramifiedSubgroup_mono d hLH e.2⟩⟩ :
      fixedSubgroup G A E) = ∏ q : I ⧸ E.subgroupOf I, f q := by
    apply Subtype.ext
    change normValue G A I E (unramifiedSubgroup_mono d hLH) y =
      (∏ q : I ⧸ E.subgroupOf I, f q : fixedSubgroup G A E)
    unfold normValue
    rw [show ((∏ q : I ⧸ E.subgroupOf I, f q : fixedSubgroup G A E) : A) =
        ∏ q : I ⧸ E.subgroupOf I, (f q : A) from
      map_prod (fixedSubgroup G A E).subtype f Finset.univ]
    apply Finset.prod_congr rfl
    intro q _
    let r : I := Quotient.out q
    have hrq : (QuotientGroup.mk r : I ⧸ E.subgroupOf I) = q :=
      Quotient.out_eq' q
    rw [← hrq]
    have hleft : cosetAction G A I E (unramifiedSubgroup_mono d hLH)
        y (QuotientGroup.mk r) = (r : G) • (y : A) := rfl
    have hright : ((f (QuotientGroup.mk r) : fixedSubgroup G A E) : A) =
        (r : G) • (y : A) := by
      dsimp only [f]
      change ((Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I) : G) •
        (y : A) = (r : G) • (y : A)
      have hr : (Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I)⁻¹ * r ∈
          E.subgroupOf I := by
        exact QuotientGroup.eq.mp
          (Quotient.out_eq' (QuotientGroup.mk r : I ⧸ E.subgroupOf I))
      have hfix := y.2 ⟨_, hr⟩
      have hfix' :
          (((((Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I)⁻¹ * r : I) : G)) •
            (y : A)) = (y : A) := hfix
      calc
        ((Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I) : G) •
            (y : A) =
          ((Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I) : G) •
            (((((Quotient.out (QuotientGroup.mk r : I ⧸ E.subgroupOf I) : I)⁻¹ * r : I) : G)) •
              (y : A)) := by rw [hfix']
        _ = (r : G) • (y : A) := by
          rw [← mul_smul]
          congr 1
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
    exact hleft.trans hright.symm
  rw [heq]
  exact hprod

theorem actualUniversalUnitNormSubgroup_mem_iff_normal
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H : OpenSubgroup G) (u : actualFiniteUnitSubgroup hd v H) :
    u ∈ actualUniversalUnitNormSubgroup hd v H ↔
      ∀ L : {L : OpenSubgroup G // L ≤ H},
        (∀ g ∈ H, ∀ x ∈ L.1, g * x * g⁻¹ ∈ L.1) →
        u ∈ (actualFiniteUnitNorm hd v H L.1 L.2).range := by
  constructor
  · intro hu L _
    exact (actualUniversalUnitNormSubgroup_mem_iff hd v H u).mp hu L
  · intro hu
    apply (actualUniversalUnitNormSubgroup_mem_iff hd v H u).mpr
    intro L
    let N := actualNormalUnramifiedRefinement H L.1 L.2
    have hNL := actualNormalUnramifiedRefinement_le H L.1 L.2
    have hNH := actualNormalUnramifiedRefinement_le_upper H L.1 L.2
    have hnormal := actualNormalUnramifiedRefinement_normal H L.1 L.2
    have hmem := hu ⟨N, hNH⟩ hnormal
    exact actualFiniteUnitNorm_range_mono_of_le hd v N L.1 H
      hNL L.2 hmem



end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteNormWitnessAssembly.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- The last finite-level step of universal norm descent. A norm from a deeper
level, multiplied by an upper unit to the degree of the target level, is a
unit norm from that target level. -/
theorem actualFiniteUnitNorm_mem_of_deepNorm_mul_fixedPower
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (S M H : OpenSubgroup G) (hSM : S ≤ M) (hMH : M ≤ H)
    (x : actualFiniteUnitSubgroup hd v S)
    (z : actualFiniteUnitSubgroup hd v H)
    (a : actualFiniteUnitSubgroup hd v H)
    (ha : a.1 = openNorm S H (hSM.trans hMH) x.1 *
      z.1 ^ (M.toSubgroup.subgroupOf H.toSubgroup).index) :
    a ∈ (actualFiniteUnitNorm hd v H M hMH).range := by
  let zM : actualFiniteUnitSubgroup hd v M :=
    ⟨actualFixedInclusion M H hMH z.1,
      actual_normalizedHom_fixedInclusion_eq_one hd v M H hMH z.1 z.2⟩
  let xM : actualFiniteUnitSubgroup hd v M :=
    actualFiniteUnitNorm hd v M S hSM x
  refine ⟨xM * zM, ?_⟩
  apply Subtype.ext
  change openNorm M H hMH (xM.1 * zM.1) = a.1
  rw [map_mul, ha]
  congr 1
  · exact actual_openNorm_trans_apply S M H hSM hMH x.1
  · exact actual_openNorm_fixed_power H M hMH z.1


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedResidueDegree.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem actual_unramified_residueDegree_tower
    (S T : OpenSubgroup G) (hTS : T ≤ S)
    (hunram : S.toSubgroup ⊓ d.ker ≤ T.toSubgroup) :
    (T.toSubgroup.subgroupOf S.toSubgroup).index * residueDegree d S =
      residueDegree d T := by
  let K : Subgroup S.toSubgroup :=
    T.toSubgroup.subgroupOf S.toSubgroup
  let dS : S.toSubgroup →* Multiplicative (ZP P) :=
    d.comp S.toSubgroup.subtype
  have hker : dS.ker ≤ K := by
    intro x hx
    change x.1 ∈ T.toSubgroup
    apply hunram
    exact ⟨x.2, hx⟩
  have hKimg : K.map dS = T.toSubgroup.map d := by
    change K.map (d.comp S.toSubgroup.subtype) = T.toSubgroup.map d
    rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hTS]
  have hSimg : (⊤ : Subgroup S.toSubgroup).map dS =
      S.toSubgroup.map d := by
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  have hrel : (T.toSubgroup.map d).relIndex (S.toSubgroup.map d) =
      K.index := by
    rw [← hKimg, ← hSimg, Subgroup.relIndex_map_map]
    rw [sup_of_le_left hker, top_sup_eq]
    exact Subgroup.relIndex_top_right K
  have hmul := Subgroup.relIndex_mul_index
    (Subgroup.map_mono hTS : T.toSubgroup.map d ≤ S.toSubgroup.map d)
  rw [hrel] at hmul
  exact hmul


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedValuationTransport.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- General fixed-element valuation transport; the index factor includes
ramification when the finite tower is not unramified. -/
theorem actual_normalizedHom_fixedInclusion_pow
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (S H : OpenSubgroup G) (hSH : S ≤ H)
    (a : Fixed (A := A) H) :
    (v.normalizedHom hd S (actualFixedInclusion S H hSH a)) ^
        residueDegree d S =
      (v.normalizedHom hd H a) ^
        ((S.toSubgroup.subgroupOf H.toSubgroup).index * residueDegree d H) := by
  change v.normalizedValue S (actualFixedInclusion S H hSH a) ^
    residueDegree d S = _
  rw [v.normalizedValue_spec]
  calc
    v.valuation (openNorm S ⊤ le_top
        (actualFixedInclusion S H hSH a)) =
      v.valuation (openNorm H ⊤ le_top
        (openNorm S H hSH (actualFixedInclusion S H hSH a))) := by
          rw [actual_openNorm_trans_apply S H ⊤ hSH le_top]
    _ = (v.valuation (openNorm H ⊤ le_top a)) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index := by
      rw [show openNorm S H hSH (actualFixedInclusion S H hSH a) =
        a ^ (S.toSubgroup.subgroupOf H.toSubgroup).index from
        actual_openNorm_fixed_power H S hSH a, map_pow, map_pow]
    _ = _ := by
      rw [← v.normalizedValue_spec H a]
      change ((v.normalizedHom hd H a) ^ residueDegree d H) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index = _
      rw [← pow_mul, Nat.mul_comm]

/-- Equal source valuations yield equal pulled valuations when the two
subgroup-index products agree at the common finite stage. -/
theorem actual_normalizedHom_commonStage_eq
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (W S T : OpenSubgroup G) (hWS : W ≤ S) (hWT : W ≤ T)
    (a : Fixed (A := A) S) (b : Fixed (A := A) T)
    (hval : v.normalizedHom hd S a = v.normalizedHom hd T b)
    (hindex : (W.toSubgroup.subgroupOf S.toSubgroup).index * residueDegree d S =
      (W.toSubgroup.subgroupOf T.toSubgroup).index * residueDegree d T) :
    v.normalizedHom hd W (actualFixedInclusion W S hWS a) =
      v.normalizedHom hd W (actualFixedInclusion W T hWT b) := by
  apply zp_pow_injective (residueDegree_ne_zero hd W)
  change (v.normalizedHom hd W (actualFixedInclusion W S hWS a)) ^
      residueDegree d W =
    (v.normalizedHom hd W (actualFixedInclusion W T hWT b)) ^
      residueDegree d W
  rw [actual_normalizedHom_fixedInclusion_pow hd v W S hWS a,
    actual_normalizedHom_fixedInclusion_pow hd v W T hWT b,
    hval, hindex]

/-- Pullback along an unramified finite tower preserves the normalized
valuation, including nonunit prime powers. -/
theorem actual_normalizedHom_fixedInclusion_of_unramified
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (S H : OpenSubgroup G) (hSH : S ≤ H)
    (hunram : H.toSubgroup ⊓ d.ker ≤ S.toSubgroup)
    (a : Fixed (A := A) H) :
    v.normalizedHom hd S (actualFixedInclusion S H hSH a) =
      v.normalizedHom hd H a := by
  apply zp_pow_injective (residueDegree_ne_zero hd S)
  have hdegree := actual_unramified_residueDegree_tower H S hSH hunram
  have hbase : v.valuation
      (openNorm S ⊤ le_top (actualFixedInclusion S H hSH a)) =
      (v.valuation (openNorm H ⊤ le_top a)) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index := by
    calc
      _ = v.valuation (openNorm H ⊤ le_top
          (openNorm S H hSH (actualFixedInclusion S H hSH a))) := by
            rw [actual_openNorm_trans_apply S H ⊤ hSH le_top]
      _ = _ := by
        rw [show openNorm S H hSH (actualFixedInclusion S H hSH a) =
          a ^ (S.toSubgroup.subgroupOf H.toSubgroup).index from
          actual_openNorm_fixed_power H S hSH a, map_pow, map_pow]
  calc
    (v.normalizedHom hd S (actualFixedInclusion S H hSH a)) ^
        residueDegree d S =
        v.valuation (openNorm S ⊤ le_top
          (actualFixedInclusion S H hSH a)) :=
      v.normalizedValue_spec S _
    _ = (v.valuation (openNorm H ⊤ le_top a)) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index := hbase
    _ = (v.normalizedHom hd H a) ^ residueDegree d S := by
      rw [← v.normalizedValue_spec H a]
      change ((v.normalizedHom hd H a) ^ residueDegree d H) ^
        (S.toSubgroup.subgroupOf H.toSubgroup).index = _
      rw [← pow_mul, Nat.mul_comm, hdegree]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCorrectionUnits.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- Normalized primes from three possibly different Frobenius fixed fields
become comparable units after passage to a common unramified normal stage. -/
theorem actual_three_frobenius_corrections_are_units
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H W S₁ S₃ S₄ : OpenSubgroup G)
    (hWH : W ≤ H) (hW₁ : W ≤ S₁) (hW₃ : W ≤ S₃) (hW₄ : W ≤ S₄)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hI₁ : S₁.toSubgroup ⊓ d.ker ≤ W.toSubgroup)
    (hI₃ : S₃.toSubgroup ⊓ d.ker ≤ W.toSubgroup)
    (hI₄ : S₄.toSubgroup ⊓ d.ker ≤ W.toSubgroup)
    (π₁ : Fixed (A := A) S₁) (π₃ : Fixed (A := A) S₃)
    (π₄ : Fixed (A := A) S₄)
    (hπ₁ : v.normalizedHom hd S₁ π₁ = Multiplicative.ofAdd (1 : ZP P))
    (hπ₃ : v.normalizedHom hd S₃ π₃ = Multiplicative.ofAdd (1 : ZP P))
    (hπ₄ : v.normalizedHom hd S₄ π₄ = Multiplicative.ofAdd (1 : ZP P))
    (g : H) :
    let p₁ := actualFixedInclusion W S₁ hW₁ π₁
    let p₃ := actualFixedInclusion W S₃ hW₃ π₃
    let p₄ := actualFixedInclusion W S₄ hW₄ π₄
    v.normalizedHom hd W (p₄ * p₃⁻¹) = 1 ∧
    v.normalizedHom hd W (p₁ * p₃⁻¹) = 1 ∧
    v.normalizedHom hd W
      (p₃ * (actualFixedAction H W hWH hnormal g p₃)⁻¹) = 1 := by
  dsimp only
  have hp₁ : v.normalizedHom hd W (actualFixedInclusion W S₁ hW₁ π₁) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified
      hd v W S₁ hW₁ hI₁ π₁).trans hπ₁
  have hp₃ : v.normalizedHom hd W (actualFixedInclusion W S₃ hW₃ π₃) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified
      hd v W S₃ hW₃ hI₃ π₃).trans hπ₃
  have hp₄ : v.normalizedHom hd W (actualFixedInclusion W S₄ hW₄ π₄) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified
      hd v W S₄ hW₄ hI₄ π₄).trans hπ₄
  constructor
  · rw [map_mul, map_inv, hp₄, hp₃, mul_inv_cancel]
  constructor
  · rw [map_mul, map_inv, hp₁, hp₃, mul_inv_cancel]
  · rw [map_mul, map_inv,
      actual_normalizedHom_fixedAction hd v H W hWH hnormal g, hp₃,
      mul_inv_cancel]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CommonInertiaStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A normal common finite stage below several Frobenius fixed fields,
while retaining the lower inertia. -/
noncomputable def actualFrobeniusCommonStage
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    OpenSubgroup G :=
  actualNormalUnramifiedRefinement H (S₁ ⊓ S₃ ⊓ S₄)
    (inf_le_left.trans (inf_le_left.trans hS₁H))

theorem actualFrobeniusCommonStage_le_first
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H hI₁ hI₃ hI₄ ≤ S₁ := by
  exact (actualNormalUnramifiedRefinement_le H (S₁ ⊓ S₃ ⊓ S₄)
    (inf_le_left.trans (inf_le_left.trans hS₁H))).trans (inf_le_left.trans inf_le_left)

theorem actualFrobeniusCommonStage_le_second
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H hI₁ hI₃ hI₄ ≤ S₃ := by
  exact (actualNormalUnramifiedRefinement_le H (S₁ ⊓ S₃ ⊓ S₄)
    (inf_le_left.trans (inf_le_left.trans hS₁H))).trans (inf_le_left.trans inf_le_right)

theorem actualFrobeniusCommonStage_le_third
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H hI₁ hI₃ hI₄ ≤ S₄ := by
  exact (actualNormalUnramifiedRefinement_le H (S₁ ⊓ S₃ ⊓ S₄)
    (inf_le_left.trans (inf_le_left.trans hS₁H))).trans inf_le_right

theorem actualFrobeniusCommonStage_contains_lowerInertia
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    unramifiedSubgroup D.degree.toMonoidHom L ≤
      (actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H
        hI₁ hI₃ hI₄).toSubgroup := by
  let E := unramifiedSubgroup D.degree.toMonoidHom L
  have hEH : E ≤ H.toSubgroup := inf_le_left.trans hLH
  have hES : E ≤ (S₁ ⊓ S₃ ⊓ S₄).toSubgroup := by
    intro x hx
    exact ⟨⟨hI₁ hx, hI₃ hx⟩, hI₄ hx⟩
  have hEN : ∀ g ∈ H, ∀ x ∈ E, g * x * g⁻¹ ∈ E := by
    intro g hg x hx
    refine ⟨?_, ?_⟩
    · exact (Subgroup.normal_subgroupOf_iff hLH).mp
        (show (L.toSubgroup.subgroupOf H.toSubgroup).Normal from inferInstance)
        x g hx.1 hg
    · change D.degree.toMonoidHom (g * x * g⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hx.2]
      simp
  exact actualNormalUnramifiedRefinement_contains_normal H
    (S₁ ⊓ S₃ ⊓ S₄) (inf_le_left.trans (inf_le_left.trans hS₁H))
    E hEH hES hEN


theorem actualFrobeniusCommonStage_le_upper
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H
      hI₁ hI₃ hI₄ ≤ H := by
  exact (actualFrobeniusCommonStage_le_first D H L S₁ S₃ S₄ hLH
    hS₁H hS₃H hS₄H hI₁ hI₃ hI₄).trans hS₁H

theorem actualFrobeniusCommonStage_normal
    (D : DegreeData G (ZP P))
    (H L S₁ S₃ S₄ : OpenSubgroup G) (hLH : L ≤ H)
    (hS₁H : S₁ ≤ H) (hS₃H : S₃ ≤ H) (hS₄H : S₄ ≤ H)
    (hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup)
    (hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup)
    (hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup) :
    ∀ g ∈ H, ∀ x ∈
      actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H
        hI₁ hI₃ hI₄,
      g * x * g⁻¹ ∈
        actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H
          hI₁ hI₃ hI₄ := by
  exact actualNormalUnramifiedRefinement_normal H (S₁ ⊓ S₃ ⊓ S₄)
    (inf_le_left.trans (inf_le_left.trans hS₁H))


/-- The common normal stage needed for the three actual Dwork lifts. -/
theorem actual_dwork_three_primes_commonStage
    (D : DegreeData G (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    ∃ W : OpenSubgroup G,
      W ≤ H ∧ W ≤ F₁.fixedField hd_cont hd_surj ∧
        W ≤ F₂.fixedField hd_cont hd_surj ∧
        W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj ∧
        unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup ∧
        (∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) := by
  let F₃ := F₁.mul F₂
  let S₁ := F₁.fixedField hd_cont hd_surj
  let S₃ := F₃.fixedField hd_cont hd_surj
  let S₄ := F₂.fixedField hd_cont hd_surj
  let hS₁H := F₁.fixedField_le hd_cont hd_surj
  let hS₃H := F₃.fixedField_le hd_cont hd_surj
  let hS₄H := F₂.fixedField_le hd_cont hd_surj
  let hI₁ := F₁.lower_inertia_le_fixedField hd_cont hd_surj
  let hI₃ := F₃.lower_inertia_le_fixedField hd_cont hd_surj
  let hI₄ := F₂.lower_inertia_le_fixedField hd_cont hd_surj
  let W := actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH
    hS₁H hS₃H hS₄H hI₁ hI₃ hI₄
  exact ⟨W,
    actualFrobeniusCommonStage_le_upper D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄,
    actualFrobeniusCommonStage_le_first D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄,
    actualFrobeniusCommonStage_le_third D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄,
    actualFrobeniusCommonStage_le_second D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄,
    actualFrobeniusCommonStage_contains_lowerInertia D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄,
    actualFrobeniusCommonStage_normal D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄⟩


/-- At the common normal stage the three valuation-one Frobenius primes
produce the unit correction factors used by the product calculation. -/
theorem actual_dwork_three_prime_corrections_are_units
    (D : DegreeData G (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) :
    ∃ W : OpenSubgroup G,
      ∃ hWH : W ≤ H,
      ∃ hW₁ : W ≤ F₁.fixedField hd_cont hd_surj,
      ∃ hW₄ : W ≤ F₂.fixedField hd_cont hd_surj,
      ∃ hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj,
      ∃ hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W,
      ∀ g : H,
        let p₁ := actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
        let p₃ := actualFixedInclusion W _ hW₃ ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
        let p₄ := actualFixedInclusion W _ hW₄ (F₂.chosenPrime hd_cont hd_surj v)
        v.normalizedHom hd_surj W (p₄ * p₃⁻¹) = 1 ∧
        v.normalizedHom hd_surj W (p₁ * p₃⁻¹) = 1 ∧
        v.normalizedHom hd_surj W
          (p₃ * (actualFixedAction H W hWH hnormal g p₃)⁻¹) = 1 := by
  obtain ⟨W, hWH, hW₁, hW₄, hW₃, hIW, hnormal⟩ :=
    actual_dwork_three_primes_commonStage D H L hLH hd_cont hd_surj F₁ F₂
  refine ⟨W, hWH, hW₁, hW₄, hW₃, hnormal, ?_⟩
  have hs : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index :=
    relativeIndex_hasPrimeSupport hproP H L hLH
  have hI₁ : (F₁.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨F₁.fixedField_inertia_le_lower hd_cont hd_surj hs hx, hx.2⟩
  have hI₃ : ((F₁.mul F₂).fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨(F₁.mul F₂).fixedField_inertia_le_lower hd_cont hd_surj hs hx, hx.2⟩
  have hI₄ : (F₂.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨F₂.fixedField_inertia_le_lower hd_cont hd_surj hs hx, hx.2⟩
  intro g
  exact actual_three_frobenius_corrections_are_units hd_surj v H W
    (F₁.fixedField hd_cont hd_surj) ((F₁.mul F₂).fixedField hd_cont hd_surj)
    (F₂.fixedField hd_cont hd_surj) hWH hW₁ hW₃ hW₄ hnormal
    hI₁ hI₃ hI₄ (F₁.chosenPrime hd_cont hd_surj v)
    ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
    (F₂.chosenPrime hd_cont hd_surj v)
    (F₁.chosenPrime_valuation hd_cont hd_surj v)
    ((F₁.mul F₂).chosenPrime_valuation hd_cont hd_surj v)
    (F₂.chosenPrime_valuation hd_cont hd_surj v) g



end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugateFiniteLift.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- Positive-degree Frobenius lifts are stable under conjugation in the upper
finite Galois group. This is the fourth lift in the three-prime correction. -/
def DworkFiniteLift.conjugate
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H) :
    DworkFiniteLift D H L hLH
      ((QuotientGroup.mk s : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) *
        q * (QuotientGroup.mk s)⁻¹) :=
  DworkFiniteLift.ofPositiveRawDegree D H L hLH _
    (s * F.lift * s⁻¹) F.exponent F.exponent_pos
    (by
      change (QuotientGroup.mk' (L.toSubgroup.subgroupOf H.toSubgroup))
        (s * F.lift * s⁻¹) = _
      simpa only [map_mul, map_inv] using
        congrArg (fun x : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup =>
          (QuotientGroup.mk s) * x * (QuotientGroup.mk s)⁻¹) F.class_eq)
    (by
      change D.degree (s.1 * F.lift.1 * s.1⁻¹) = _
      rw [map_mul, map_mul, map_inv, F.raw_degree]
      exact mul_inv_cancel_comm _ _)

@[simp] theorem DworkFiniteLift.conjugate_lift
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H) :
    (F.conjugate s).lift = s * F.lift * s⁻¹ := rfl

@[simp] theorem DworkFiniteLift.conjugate_exponent
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H) :
    (F.conjugate s).exponent = F.exponent := rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from Common/LocalField/NormCompletion.lean. -/
section

/-!
# Completion by a family of quotient groups

Given a decreasing family of additive subgroups, the completion is the subgroup
of compatible families in the product of the corresponding quotient groups.
-/

namespace LeanNTBench.LocalField

variable {A I : Type*} [AddCommGroup A] [Preorder I]

/-- A decreasing family of additive subgroups, indexed by refinement. -/
structure QuotientSystem (A I : Type*) [AddCommGroup A] [Preorder I] where
  subgroup : I → AddSubgroup A
  antitone : ∀ {i j}, i ≤ j → subgroup j ≤ subgroup i

namespace QuotientSystem

variable (S : QuotientSystem A I)

/-- The quotient at level `i`. -/
abbrev Level (i : I) := A ⧸ S.subgroup i

/-- The map from a finer quotient to a coarser quotient. -/
def transition {i j : I} (h : i ≤ j) : S.Level j →+ S.Level i :=
  QuotientAddGroup.map (S.subgroup j) (S.subgroup i) (AddMonoidHom.id A)
    (by simpa using S.antitone h)

@[simp] theorem transition_mk {i j : I} (h : i ≤ j) (a : A) :
    S.transition h (QuotientAddGroup.mk a : S.Level j) =
      (QuotientAddGroup.mk a : S.Level i) := by
  rfl

/-- Families whose coordinates agree under every refinement map. -/
def compatible : AddSubgroup (∀ i : I, S.Level i) where
  carrier := {x | ∀ {i j}, ∀ h : i ≤ j, S.transition h (x j) = x i}
  zero_mem' := by
    intro i j h
    exact map_zero _
  add_mem' := by
    intro x y hx hy i j h
    simp [hx h, hy h]
  neg_mem' := by
    intro x hx i j h
    simp [hx h]

/-- The quotient-family completion. -/
abbrev Completion := S.compatible

/-- The canonical map sending an element to all its quotient classes. -/
def toCompletion : A →+ S.Completion where
  toFun a := ⟨fun i => QuotientAddGroup.mk a, by
    intro i j h
    exact S.transition_mk h a⟩
  map_zero' := by
    ext i
    exact map_zero (QuotientAddGroup.mk' (S.subgroup i))
  map_add' a b := by
    ext i
    exact map_add (QuotientAddGroup.mk' (S.subgroup i)) a b

/-- Evaluation of a compatible family at level `i`. -/
def projection (i : I) : S.Completion →+ S.Level i where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projection_toCompletion (i : I) (a : A) :
    S.projection i (S.toCompletion a) = QuotientAddGroup.mk a := rfl

theorem projection_compatible {i j : I} (h : i ≤ j) (x : S.Completion) :
    S.transition h (S.projection j x) = S.projection i x := x.2 h

end QuotientSystem

namespace QuotientSystem

variable {B J : Type*} [AddCommGroup B] [Preorder J]

/-- A map between quotient systems. A target level uses the indicated source
level, and the group map sends its defining subgroup into the target one. -/
structure Hom (S : QuotientSystem A I) (T : QuotientSystem B J) where
  index : J → I
  index_mono : Monotone index
  map : A →+ B
  respects : ∀ j, S.subgroup (index j) ≤ (T.subgroup j).comap map

variable {S : QuotientSystem A I} {T : QuotientSystem B J}

/-- The induced map at a quotient level. -/
def Hom.level (F : Hom S T) (j : J) : S.Level (F.index j) →+ T.Level j :=
  QuotientAddGroup.map (S.subgroup (F.index j)) (T.subgroup j) F.map (F.respects j)

@[simp] theorem Hom.level_mk (F : Hom S T) (j : J) (a : A) :
    F.level j (QuotientAddGroup.mk a : S.Level (F.index j)) =
      (QuotientAddGroup.mk (F.map a) : T.Level j) := rfl

theorem Hom.level_transition (F : Hom S T) {j k : J} (h : j ≤ k)
    (x : S.Level (F.index k)) :
    T.transition h (F.level k x) =
      F.level j (S.transition (F.index_mono h) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a => simp

/-- A quotient-system map sends compatible families to compatible families. -/
def Hom.completion (F : Hom S T) : S.Completion →+ T.Completion where
  toFun x := ⟨fun j => F.level j (x.1 (F.index j)), by
    intro j k h
    rw [F.level_transition h]
    exact congrArg (F.level j) (S.projection_compatible (F.index_mono h) x)⟩
  map_zero' := by
    ext j
    exact map_zero (F.level j)
  map_add' x y := by
    ext j
    exact map_add (F.level j) (x.1 (F.index j)) (y.1 (F.index j))

@[simp] theorem Hom.completion_toCompletion (F : Hom S T) (a : A) :
    F.completion (S.toCompletion a) = T.toCompletion (F.map a) := by
  ext j
  rfl

end QuotientSystem

end LeanNTBench.LocalField

end

/- Inlined from Common/ClassField/Modulation.lean. -/
section

namespace LeanNTBench.ClassField


namespace Sec6B

open scoped BigOperators

universe u v

/- ═══════════════════════════════════════════════════════════════════════════
   Shared section: `B(G)`, `G`-modulations, Galois maps, inertia/ramification.
   ═══════════════════════════════════════════════════════════════════════════ -/

namespace IV_6_common

open CategoryTheory

/-- Auxiliary instance so that `ℤ_[p]` may be indexed by `Nat.Primes`. -/
instance instFactPrime (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ`: the product `∏_p ℤ_p` over all primes, canonically isomorphic
(by CRT) to the profinite completion `Ẑ = varprojlim ℤ/nℤ` of `ℤ`. -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- An object of `B(G)`: a finite set with a continuous `G`-operation (all point
stabilizers open). -/
structure BSet : Type (u + 1) where
  carrier : Type u
  [fin : Finite carrier]
  [act : MulAction G carrier]
  cont : ∀ x : carrier, IsOpen {σ : G | σ • x = x}

instance (X : BSet G) : Finite X.carrier := X.fin
instance (X : BSet G) : MulAction G X.carrier := X.act

/-- The category `B(G)` of finite continuous `G`-sets, with `G`-equivariant maps
as morphisms. -/
instance : Category (BSet G) where
  Hom X Y := {φ : X.carrier → Y.carrier // ∀ (σ : G) (x : X.carrier), φ (σ • x) = σ • φ x}
  id X := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun σ x => by simp [f.2, g.2]⟩

/-- `Z` is the disjoint union `X ⊔ Y` via `i : X → Z`, `j : Y → Z`. -/
def IsDisjointUnion (X Y Z : BSet G) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  Function.Injective i.1 ∧ Function.Injective j.1 ∧
    (∀ z : Z.carrier, (∃ x, i.1 x = z) ∨ (∃ y, j.1 y = z)) ∧
    ∀ (x : X.carrier) (y : Y.carrier), i.1 x ≠ j.1 y

/-- The square `X ←g'– X' –f'→ Y'`, `X –f→ Y ←g– Y'` is **cartesian**: it
commutes and `X'` is the fibre product `X ×_Y Y'`. -/
def IsCartesianSq (X Y X' Y' : BSet G) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop :=
  (∀ w : X'.carrier, f.1 (g'.1 w) = g.1 (f'.1 w)) ∧
    ∀ (a : X.carrier) (b : Y'.carrier), f.1 a = g.1 b →
      ∃! w : X'.carrier, g'.1 w = a ∧ f'.1 w = b

/-- A **`G`-modulation** (Mackey functor): a double functor `A = (A^*, A_*)` with
`A^*(X) = A_*(X) = A(X)` (`obj`), contravariant `pull =: f^*`, covariant
`push =: f_*`, satisfying additivity on disjoint unions and the Mackey
base-change condition on cartesian squares. -/
structure GModulation : Type (u + 1) where
  obj : BSet G → AddCommGrpCat.{u}
  pull : ∀ {X Y : BSet G}, (X ⟶ Y) → (obj Y →+ obj X)
  push : ∀ {X Y : BSet G}, (X ⟶ Y) → (obj X →+ obj Y)
  pull_id : ∀ X : BSet G, pull (𝟙 X) = AddMonoidHom.id _
  push_id : ∀ X : BSet G, push (𝟙 X) = AddMonoidHom.id _
  pull_comp : ∀ {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z),
    pull (f ≫ g) = (pull f).comp (pull g)
  push_comp : ∀ {X Y Z : BSet G} (f : X ⟶ Y) (g : Y ⟶ Z),
    push (f ≫ g) = (push g).comp (push f)
  additive : ∀ {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z),
    IsDisjointUnion G X Y Z i j →
    Function.Bijective (fun c : obj Z => (pull i c, pull j c))
  mackey : ∀ {X Y X' Y' : BSet G} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y), IsCartesianSq G X Y X' Y' g' f' f g →
    (push f').comp (pull g') = (pull g).comp (push f)

/-- A homomorphism `h : A → B` of `G`-modulations: components `h(X)` representing
natural transformations `A^* → B^*` and `A_* → B_*`. -/
@[ext]
structure GModulationHom (M N : GModulation G) : Type (u + 1) where
  app : ∀ X : BSet G, M.obj X →+ N.obj X
  natural_pull : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app X).comp (M.pull f) = (N.pull f).comp (app Y)
  natural_push : ∀ {X Y : BSet G} (f : X ⟶ Y),
    (app Y).comp (M.push f) = (N.push f).comp (app X)

/-- `X` is **connected** (nonempty and transitive). -/
def IsConn (X : BSet G) : Prop :=
  Nonempty X.carrier ∧ ∀ a b : X.carrier, ∃ σ : G, σ • a = b

/-- `G(X|Y) = Aut_Y(X)`: the group of `G`-equivariant automorphisms of `X` over
`Y`, as a subgroup of `Equiv.Perm X.carrier`. -/
def deck {X Y : BSet G} (f : X ⟶ Y) : Subgroup (Equiv.Perm X.carrier) where
  carrier := {e : Equiv.Perm X.carrier |
    (∀ (σ : G) (a : X.carrier), e (σ • a) = σ • e a) ∧ ∀ a : X.carrier, f.1 (e a) = f.1 a}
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

/-- A deck transformation `e ∈ G(X|Y)`, regarded as an endomorphism `X ⟶ X`
in `B(G)`; its `pull` is the operator `e^*` acting on `A(X)`. -/
def deckMor {X Y : BSet G} (f : X ⟶ Y) (e : ↥(deck G f)) : X ⟶ X :=
  ⟨(e.1 : Equiv.Perm X.carrier), e.2.1⟩

/-- `f : X → Y` is **Galois**: `X` and `Y` are connected and `G(X|Y)` operates
transitively on the fibres `f⁻¹(y)`. -/
def IsGaloisMap {X Y : BSet G} (f : X ⟶ Y) : Prop :=
  IsConn G X ∧ IsConn G Y ∧ ∀ a b : X.carrier, f.1 a = f.1 b → ∃ e ∈ deck G f, e a = b

/-- `d(G_x) ⊆ Ẑ`: the additive subgroup generated by the image, under `d`, of the
stabilizer `G_x = π₁(X, x)`. -/
noncomputable def dImg (d : G → ZHatModel) {X : BSet G} (x : X.carrier) : AddSubgroup ZHatModel :=
  AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G))

/-- The **inertia degree** `f_{X|Y} = (d(G_y) : d(G_x))` of `f : X → Y`
(connected, base point `x`, `y = f x`); `d(G_x) ⊆ d(G_y)` since `G_x ⊆ G_y`. -/
noncomputable def inertiaDeg (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier) : ℕ :=
  (dImg G d x).relIndex (dImg G d (f.1 x))

/-- `ker(d) ≤ G` for an additive homomorphism `d : G → Ẑ`. -/
def dKernel (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : Subgroup G where
  carrier := {σ : G | d σ = 0}
  one_mem' := by
    show d (1 : G) = 0
    have h := hd 1 1; rw [one_mul] at h; linear_combination -h
  mul_mem' := by
    intro a b ha hb
    show d (a * b) = 0
    rw [hd a b, ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    show d a⁻¹ = 0
    have h1 : d (1 : G) = 0 := by have h := hd 1 1; rw [one_mul] at h; linear_combination -h
    have h := hd a a⁻¹; rw [mul_inv_cancel, h1, ha, zero_add] at h; exact h.symm

/-- The inertia subgroup `I_x = ker(d : G_x → Ẑ) = ker d ⊓ G_x`. -/
def inertiaSub (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) : Subgroup G :=
  dKernel G d hd ⊓ MulAction.stabilizer G x

/-- The **ramification index** `e_{X|Y} = (I_y : I_x)` of `f : X → Y` (connected,
base point `x`, `y = f x`); `I_x ⊆ I_y`. -/
noncomputable def ramIdx (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) : ℕ :=
  (inertiaSub G d hd x).relIndex (inertiaSub G d hd (f.1 x))

/-- `f : X → Y` is **unramified** if its ramification index is `1`. -/
def Unramified (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) : Prop :=
  ramIdx G d hd f x = 1

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The connected object `G/G_K = G/U` of `B(G)` for an open subgroup `U`
(finite by compactness; stabilizers are conjugates of `U`, hence open). -/
def quotObj (U : Subgroup G) (hU : IsOpen (U : Set G)) : BSet G where
  carrier := G ⧸ U
  fin := Subgroup.quotient_finite_of_isOpen U hU
  act := inferInstance
  cont := fun c => by
    refine QuotientGroup.induction_on c fun τ => ?_
    have hset : {σ : G | σ • (QuotientGroup.mk τ : G ⧸ U) = QuotientGroup.mk τ}
        = (fun σ : G => (σ * τ)⁻¹ * τ) ⁻¹' (U : Set G) := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
        MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    rw [hset]
    exact hU.preimage (by fun_prop)

end IV_6_common
namespace IV_6_ex15
open IV_6_common CategoryTheory
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- `Zmod` (with connected identifications `ι`) **is the `Ẑ`-modulation** defined
by `d`: for a map `f : X → Y` of connected `G`-sets (base point `x`, `y = f x`),
`f^* = pull f` is multiplication by the ramification index `e_{X|Y}` and
`f_* = push f` is multiplication by the inertia degree `f_{X|Y}`. -/
def IsZHatMod (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (ι : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel)) : Prop :=
  ∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y) (x : X.carrier),
    (∀ c : Zmod.obj Y, ι X hX (Zmod.pull f c) = (ramIdx G d hd f x) • ι Y hY c) ∧
    (∀ c : Zmod.obj X, ι Y hY (Zmod.push f c) = (inertiaDeg G d f x) • ι X hX c)

end IV_6_ex15

namespace IV_6_ex17

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A **henselian valuation of a `G`-modulation `A`** (definition folded into the
exercise): a homomorphism of modulations `v : A → Ẑ` such that the submodulation
`v(A) ⊆ Ẑ` comes from a subgroup `Z ⊆ Ẑ` (the same on every connected `X`) with
`ℤ ⊆ Z` and `Z/nZ = ℤ/nℤ` for all `n ≥ 1`.  (The kernel `U`, with
`U(X) = ker(v.app X)`, is Neukirch's unit submodulation.) -/
def IsHenselianVal (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (_hZ : IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod) : Prop :=
  ∃ Z : AddSubgroup ZHatModel,
    -- ℤ ⊆ Z
    (∀ m : ℤ, (m : ZHatModel) ∈ Z) ∧
    -- Z/nZ = ℤ/nℤ:  Z = ℤ + nZ and ℤ ∩ nZ ⊆ nℤ, for all n ≥ 1
    (∀ n : ℕ, 0 < n → ∀ z ∈ Z, ∃ (m : ℤ) (w : ZHatModel), w ∈ Z ∧ z = (m : ZHatModel) + n • w) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ, ((m : ZHatModel) ∈ (fun w => (n : ℤ) • w) '' (Z : Set ZHatModel)) →
      (n : ℤ) ∣ m) ∧
    -- v(A) comes from Z (identically on every connected object)
    (∀ (X : BSet G) (hX : IsConn G X),
      AddSubgroup.map (ιZ X hX).toAddMonoidHom (v.app X).range = Z)

end IV_6_ex17

namespace IV_6_ex18

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The **hypotheses of Exercise 18** on a `G`-modulation `A` with henselian
valuation `v : A → Ẑ` (unit submodulation `U(X) = ker(v.app X)`):

(1) for every unramified map `f : X → Y` of connected `G`-sets (base point `x`)
and every generator `φ` of the (cyclic) deck group `G(X|Y)`, the sequence
`0 → U(Y) --f^*--> U(X) --(φ^*-1)--> U(X) --f_*--> U(Y) → 0` is exact
(written elementwise; `φ^* = A.pull (deckMor φ)`, `f^* = A.pull f`,
`f_* = A.push f`);

(2) `A(Y)^{[X:Y]} ⊆ f_* A(X)` for every Galois map `f : X → Y`
(`A(Y)^{[X:Y]}` written additively as `[X:Y] • A(Y)`, `[X:Y] = #f⁻¹(y)`). -/
def Hyp18 (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G) (A : GModulation G) (v : GModulationHom G A Zmod) : Prop :=
  (∀ (X Y : BSet G), IsConn G X → IsConn G Y → ∀ (f : X ⟶ Y) (x : X.carrier),
      Unramified G d hd f x → ∀ (φ : ↥(deck G f)),
      (∀ ε : ↥(deck G f), ∃ k : ℕ, ε = φ ^ k) →
      (∀ b : A.obj Y, v.app Y b = 0 → A.pull f b = 0 → b = 0) ∧
      (∀ a : A.obj X, v.app X a = 0 →
        (A.pull (deckMor G f φ) a - a = 0 ↔ ∃ b : A.obj Y, v.app Y b = 0 ∧ A.pull f b = a)) ∧
      (∀ a : A.obj X, v.app X a = 0 →
        (A.push f a = 0 ↔ ∃ a' : A.obj X, v.app X a' = 0 ∧ A.pull (deckMor G f φ) a' - a' = a)) ∧
      (∀ b : A.obj Y, v.app Y b = 0 → ∃ a : A.obj X, v.app X a = 0 ∧ A.push f a = b)) ∧
  (∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f → ∀ (y : Y.carrier) (b : A.obj Y),
      (Nat.card {a : X.carrier // f.1 a = y}) • b ∈ (A.push f).range)

end IV_6_ex18

namespace IV_6_ex19

open IV_6_common CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The **additional hypothesis of Exercise 19**: for every Galois `f : X → Y`
with cyclic `G(X|Y)` (generator `σ`), `(A(Y) : f_* A(X)) = [X:Y]` and
`ker f_* = im(σ^* - 1)` (`f_* = A.push f`, `σ^* = A.pull (deckMor σ)`). -/
def Hyp19 (A : GModulation G) : Prop :=
  ∀ (X Y : BSet G) (f : X ⟶ Y), IsGaloisMap G f → ∀ (σ : ↥(deck G f)),
    (∀ ε : ↥(deck G f), ∃ k : ℕ, ε = σ ^ k) → ∀ (y : Y.carrier),
    (A.push f).range.index = Nat.card {a : X.carrier // f.1 a = y} ∧
    (A.push f).ker = ((A.pull (deckMor G f σ)) - AddMonoidHom.id (A.obj X)).range

end IV_6_ex19

/- ═══════════════ IV.6 Exercise 20 — the canonical A → π^{ab} with kernel NA, inducing Â ≅ π^{ab} ═══════════════ -/

namespace IV_6_ex20

open IV_6_common CategoryTheory
open LeanNTBench.LocalField

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A continuous group homomorphism induces a homomorphism on topological
abelianizations. This gives the covariant maps of `πᵃᵇ` on connected orbits. -/
noncomputable def topAbelianizationMap {H K : Type*} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup H] [IsTopologicalGroup K]
    (f : H →* K) (hf : Continuous f) :
    TopologicalAbelianization H →* TopologicalAbelianization K := by
  apply QuotientGroup.map (commutator H).topologicalClosure
    (commutator K).topologicalClosure f
  apply Subgroup.topologicalClosure_minimal
  · intro x hx
    have hmap : f x ∈ (commutator H).map f := ⟨x, hx, rfl⟩
    have hle : (commutator H).map f ≤ commutator K := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact Subgroup.le_topologicalClosure _ (hle hmap)
  · exact (Subgroup.isClosed_topologicalClosure _).preimage hf

/-- Inclusion of open subgroups induces the covariant map between the
topological abelianizations attached to their transitive `G`-sets. -/
noncomputable def orbitTopAbelianizationPush
    (U V : Subgroup G) (h : V ≤ U) :
    TopologicalAbelianization ↥V →* TopologicalAbelianization ↥U :=
  topAbelianizationMap
    { toFun := fun x => ⟨x.1, h x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    (by
      change Continuous (fun x : ↥V => (⟨x.1, h x.2⟩ : ↥U))
      exact Continuous.subtype_mk continuous_subtype_val _)

/-- The raw transfer underlying the contravariant map on `πᵃᵇ`. Its source is
`U`; descent through the closed commutator quotient of `U` requires continuity. -/
noncomputable def orbitTransferRaw (U V : Subgroup G) (h : V ≤ U)
    (hFI : (V.subgroupOf U).FiniteIndex) :
    ↥U →* TopologicalAbelianization ↥V := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  exact MonoidHom.transfer
    ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- A term in the finite product defining transfer, written with a fixed
transversal. -/
noncomputable def transferTerm {K : Type*} [Group K] (H : Subgroup K)
    (T : H.LeftTransversal) (q : K ⧸ H) (g : K) : H :=
  ⟨(T.2.leftQuotientEquiv q : K)⁻¹ *
      ((g • T).2.leftQuotientEquiv q : K),
    QuotientGroup.leftRel_apply.mp <|
      Quotient.exact' ((T.2.leftQuotientEquiv.symm_apply_apply q).trans
        ((g • T).2.leftQuotientEquiv.symm_apply_apply q).symm)⟩

theorem transferTerm_continuous {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K]
    (H : Subgroup K) (hH : IsOpen (H : Set K))
    (T : H.LeftTransversal) (q : K ⧸ H) :
    Continuous (transferTerm H T q) := by
  letI : DiscreteTopology (K ⧸ H) := QuotientGroup.discreteTopology hH
  have hs : Continuous (fun q : K ⧸ H => (T.2.leftQuotientEquiv q : K)) :=
    continuous_of_discreteTopology
  have hq : Continuous (fun g : K => g⁻¹ • q) :=
    continuous_smul.comp (continuous_inv.prodMk continuous_const)
  have hval : Continuous (fun g : K =>
      (T.2.leftQuotientEquiv q : K)⁻¹ * g *
        (T.2.leftQuotientEquiv (g⁻¹ • q) : K)) := by
    fun_prop
  apply Continuous.subtype_mk
  convert hval using 1
  funext g
  simpa only [smul_eq_mul, mul_assoc] using
    congrArg (fun t : K => (T.2.leftQuotientEquiv q : K)⁻¹ * t)
      (Subgroup.smul_apply_eq_smul_apply_inv_smul g T q)

/-- Transfer to a topological commutative group is continuous when the
finite-index subgroup is open and the input homomorphism is continuous. -/
theorem continuous_transfer {K B : Type*} [Group K] [CommGroup B]
    [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace B] [IsTopologicalGroup B]
    (H : Subgroup K) [hFI : H.FiniteIndex] (hH : IsOpen (H : Set K))
    (φ : H →* B) (hφ : Continuous φ) :
    Continuous (MonoidHom.transfer φ) := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  have hform (g : K) : MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (transferTerm H T q g) := by
    rw [MonoidHom.transfer_def φ T g]
    rfl
  have hprod : Continuous (fun g : K =>
      ∏ q : K ⧸ H, φ (transferTerm H T q g)) := by
    apply continuous_finset_prod
    intro q _
    exact hφ.comp (transferTerm_continuous H hH T q)
  simpa only [← hform] using hprod

theorem subgroupOf_isOpen (U V : Subgroup G) (hV : IsOpen (V : Set G)) :
    IsOpen (V.subgroupOf U : Set ↥U) := by
  convert hV.preimage continuous_subtype_val using 1

theorem subgroupOf_finiteIndex (U V : Subgroup G)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    (V.subgroupOf U).FiniteIndex := by
  letI : CompactSpace ↥U :=
    isCompact_iff_compactSpace.mp ((U.isClosed_of_isOpen hU).isCompact)
  letI : Finite (↥U ⧸ V.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen _ (subgroupOf_isOpen G U V hV)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem orbitTransferRaw_continuous (U V : Subgroup G) (h : V ≤ U)
    (hV : IsOpen (V : Set G)) (hFI : (V.subgroupOf U).FiniteIndex) :
    Continuous (orbitTransferRaw G U V h hFI) := by
  letI : (V.subgroupOf U).FiniteIndex := hFI
  let φ : V.subgroupOf U →* TopologicalAbelianization ↥V :=
    (QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  have hφ : Continuous φ := by
    apply Continuous.comp QuotientGroup.continuous_mk
    change Continuous (fun x : V.subgroupOf U =>
      (⟨(x.1.1 : G), x.2⟩ : ↥V))
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  exact continuous_transfer (V.subgroupOf U) (subgroupOf_isOpen G U V hV) φ hφ

/-- A continuous homomorphism into a Hausdorff commutative group descends
through the closed commutator subgroup. -/
noncomputable def topAbelianizationLift {K B : Type*} [Group K] [CommGroup B]
    [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace B] [T1Space B]
    (f : K →* B) (hf : Continuous f) : TopologicalAbelianization K →* B := by
  apply QuotientGroup.lift (commutator K).topologicalClosure f
  apply Subgroup.topologicalClosure_minimal
  · exact Abelianization.commutator_subset_ker f
  · have hclosed : IsClosed {x : K | f x = 1} :=
      isClosed_singleton.preimage hf
    convert hclosed using 1

/-- Transfer on topological abelianizations of open subgroups, in the
contravariant direction of the `πᵃᵇ`-modulation. -/
noncomputable def orbitTopAbelianizationPull (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    TopologicalAbelianization ↥U →* TopologicalAbelianization ↥V := by
  letI : T1Space (TopologicalAbelianization ↥V) :=
    QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
  let hFI := subgroupOf_finiteIndex G U V hU hV
  exact topAbelianizationLift
    (orbitTransferRaw G U V h hFI)
    (orbitTransferRaw_continuous G U V h hV hFI)

theorem stabilizer_le_map {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) := by
  intro σ hσ
  change σ • f.1 x = f.1 x
  rw [← f.2 σ x, hσ]

/-- Moving the base point of a transitive `G`-set conjugates its stabilizer. -/
def stabilizerConj {X : BSet G} (x : X.carrier) (σ : G) :
    ↥(MulAction.stabilizer G x) →* ↥(MulAction.stabilizer G (σ • x)) where
  toFun h := ⟨σ * h.1 * σ⁻¹, by
    change (σ * h.1 * σ⁻¹) • (σ • x) = σ • x
    simp only [mul_smul, inv_smul_smul]
    rw [h.2]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change σ * (a.1 * b.1) * σ⁻¹ =
      (σ * a.1 * σ⁻¹) * (σ * b.1 * σ⁻¹)
    group

theorem stabilizerConj_continuous {X : BSet G} (x : X.carrier) (σ : G) :
    Continuous (stabilizerConj G x σ) := by
  change Continuous (fun h : ↥(MulAction.stabilizer G x) =>
    (⟨σ * h.1 * σ⁻¹, _⟩ : ↥(MulAction.stabilizer G (σ • x))))
  exact Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

/-- The canonical change of pointed orbit on topological abelianizations. -/
noncomputable def orbitTopAbelianizationConj {X : BSet G}
    (x : X.carrier) (σ : G) :
    TopologicalAbelianization ↥(MulAction.stabilizer G x) →*
      TopologicalAbelianization ↥(MulAction.stabilizer G (σ • x)) :=
  topAbelianizationMap (stabilizerConj G x σ)
    (stabilizerConj_continuous G x σ)

/-- The concrete connected-orbit data of the `πᵃᵇ`-modulation. Every
connected object is the abelianization of a point stabilizer, and every map
acts by the actual transfer and inclusion homomorphisms. -/
def IsPiAbModulation (Pmod : GModulation G)
    (ι : ∀ (X : BSet G), IsConn G X →
      ∀ x : X.carrier, Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    Prop :=
  (∀ (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : G) (a : Pmod.obj X),
      ι X hX (σ • x) a =
        (orbitTopAbelianizationConj G x σ).toAdditive (ι X hX x a)) ∧
  ∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier),
    (∀ a : Pmod.obj Y,
      ι X hX x (Pmod.pull f a) =
        (orbitTopAbelianizationPull G
          (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
          (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
          (ι Y hY (f.1 x) a)) ∧
    (∀ a : Pmod.obj X,
      ι Y hY (f.1 x) (Pmod.push f a) =
        (orbitTopAbelianizationPush G
          (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
          (stabilizer_le_map G f x)).toAdditive (ι X hX x a))

/-- A Galois cover of `X`, used as an index for its norm quotients. -/
structure NormCover (X : BSet G) : Type (u + 1) where
  source : BSet G
  map : source ⟶ X
  galois : IsGaloisMap G map

/-- `c ≤ d` means that `d` refines `c`. -/
def NormCover.Refines {X : BSet G} (c d : NormCover G X) : Prop :=
  ∃ g : d.source ⟶ c.source, g ≫ c.map = d.map

instance (X : BSet G) : Preorder (NormCover G X) where
  le := NormCover.Refines G
  le_refl := by
    intro c
    exact ⟨𝟙 c.source, by simp⟩
  le_trans := by
    intro c d e hcd hde
    obtain ⟨g, hg⟩ := hcd
    obtain ⟨h, hh⟩ := hde
    refine ⟨h ≫ g, ?_⟩
    rw [Category.assoc, hg, hh]

/-- The norm subgroup of a cover, as an actual image in `A(X)`. -/
def normSubgroup (A : GModulation G) {X : BSet G} (c : NormCover G X) :
    AddSubgroup (A.obj X) := (A.push c.map).range

/-- Refinement sends norm images into norm images. -/
theorem normSubgroup_antitone (A : GModulation G) {X : BSet G}
    {c d : NormCover G X} (h : c ≤ d) :
    normSubgroup G A d ≤ normSubgroup G A c := by
  obtain ⟨g, hg⟩ := h
  change (A.push d.map).range ≤ (A.push c.map).range
  rw [← hg, A.push_comp]
  rintro x ⟨a, rfl⟩
  exact ⟨A.push g a, rfl⟩

/-- The quotient system `A(X) / N_{Y|X} A(Y)` over all Galois covers of `X`. -/
def normQuotientSystem (A : GModulation G) (X : BSet G) :
    QuotientSystem (A.obj X) (NormCover G X) where
  subgroup := normSubgroup G A
  antitone := fun h => normSubgroup_antitone G A h

/-- The actual inverse-limit carrier at `X`: compatible quotient classes. -/
abbrev normCompletion (A : GModulation G) (X : BSet G) : Type (u + 1) :=
  (normQuotientSystem G A X).Completion

/-- The canonical map into the objectwise norm completion. -/
def normCompletionMap (A : GModulation G) (X : BSet G) :
    A.obj X →+ normCompletion G A X :=
  (normQuotientSystem G A X).toCompletion

/-- Geometric refinement needed to push quotient classes along `f`. At every
Galois cover of `Y` it selects a Galois cover of `X` whose composite through
`f` factors through the original cover. -/
structure NormCoverPushRefinement {X Y : BSet G} (f : X ⟶ Y) where
  index : NormCover G Y → NormCover G X
  index_mono : Monotone index
  factor : ∀ c : NormCover G Y, (index c).source ⟶ c.source
  factor_comm : ∀ c, factor c ≫ c.map = (index c).map ≫ f

/-- Kernel of the action on a finite continuous `G`-set. -/
def actionKernel (X : BSet G) : Subgroup G :=
  (MulAction.toPermHom G X.carrier).ker

theorem actionKernel_isOpen (X : BSet G) : IsOpen (actionKernel G X : Set G) := by
  have h : IsOpen (⋂ x : X.carrier, {σ : G | σ • x = x}) :=
    isOpen_iInter_of_finite X.cont
  convert h using 1
  ext σ
  simp [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff]

theorem actionKernel_le_stabilizer (X : BSet G) (x : X.carrier) :
    actionKernel G X ≤ MulAction.stabilizer G x := by
  intro σ hσ
  have h : ∀ y : X.carrier, σ • y = y := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hσ
  exact h x

/-- A canonical open normal subgroup fixing both the source object and a
chosen target cover pointwise. -/
def commonActionKernel {Y : BSet G} (c : NormCover G Y) (X : BSet G) : Subgroup G :=
  actionKernel G X ⊓ actionKernel G c.source

theorem commonActionKernel_isOpen {X Y : BSet G} (c : NormCover G Y) :
    IsOpen (commonActionKernel G c X : Set G) :=
  (actionKernel_isOpen G X).inter (actionKernel_isOpen G c.source)

theorem commonActionKernel_le_stabilizer_left {X Y : BSet G}
    (c : NormCover G Y) (x : X.carrier) :
    commonActionKernel G c X ≤ MulAction.stabilizer G x :=
  (inf_le_left).trans (actionKernel_le_stabilizer G X x)

theorem commonActionKernel_le_stabilizer_right {X Y : BSet G}
    (c : NormCover G Y) (z : c.source.carrier) :
    commonActionKernel G c X ≤ MulAction.stabilizer G z :=
  (inf_le_right).trans (actionKernel_le_stabilizer G c.source z)

/-- An equivariant map from `G/N` is specified by a point fixed by `N`. -/
def quotientPointMap (N : Subgroup G) {X : BSet G} (x : X.carrier)
    (hN : N ≤ MulAction.stabilizer G x) : (G ⧸ N) → X.carrier :=
  fun q => Quotient.liftOn' q (· • x) (by
    intro a b hab
    calc
      a • x = a • ((a⁻¹ * b) • x) := by rw [hN (QuotientGroup.leftRel_apply.mp hab)]
      _ = b • x := by rw [smul_smul, mul_inv_cancel_left])

@[simp] theorem quotientPointMap_mk (N : Subgroup G) {X : BSet G} (x : X.carrier)
    (hN : N ≤ MulAction.stabilizer G x) (σ : G) :
    quotientPointMap G N x hN (QuotientGroup.mk σ) = σ • x := rfl

/-- The orbit map as a morphism of finite continuous `G`-sets. -/
def quotientPointMor (N : Subgroup G) (hOpen : IsOpen (N : Set G))
    {X : BSet G} (x : X.carrier) (hN : N ≤ MulAction.stabilizer G x) :
    quotObj G N hOpen ⟶ X :=
  ⟨quotientPointMap G N x hN, by
    intro σ q
    induction q using QuotientGroup.induction_on with
    | _ τ =>
      change quotientPointMap G N x hN (QuotientGroup.mk (σ * τ)) = _
      simp [quotientPointMap_mk, smul_smul]⟩

instance (X : BSet G) : (actionKernel G X).Normal :=
  (MulAction.toPermHom G X.carrier).normal_ker

instance {Y : BSet G} (c : NormCover G Y) (X : BSet G) :
    (commonActionKernel G c X).Normal :=
  Subgroup.normal_inf_normal _ _

/-- For normal `N`, the orbit map `G/N → X` is a Galois cover whenever `X`
is connected: its deck transformations are right translations. -/
theorem quotientPointMor_isGalois (N : Subgroup G) [N.Normal]
    (hOpen : IsOpen (N : Set G)) {X : BSet G} (hX : IsConn G X)
    (x : X.carrier) (hN : N ≤ MulAction.stabilizer G x) :
    IsGaloisMap G (quotientPointMor G N hOpen x hN) := by
  refine ⟨⟨⟨QuotientGroup.mk (1 : G)⟩, ?_⟩, hX, ?_⟩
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
        have heq : g • x = h • x := by simpa [quotientPointMor, quotientPointMap_mk] using hab
        let t : G ⧸ N := QuotientGroup.mk (g⁻¹ * h)
        let e : Equiv.Perm (G ⧸ N) := Equiv.mulRight t
        have ht : (g⁻¹ * h) • x = x := by
          calc
            (g⁻¹ * h) • x = g⁻¹ • (h • x) := by rw [mul_smul]
            _ = g⁻¹ • (g • x) := congrArg (g⁻¹ • ·) heq.symm
            _ = x := by simp [smul_smul]
        refine ⟨e, ⟨?_, ?_⟩, ?_⟩
        · intro σ q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change QuotientGroup.mk σ * QuotientGroup.mk k * t =
              QuotientGroup.mk σ * (QuotientGroup.mk k * t)
            exact mul_assoc _ _ _
        · intro q
          induction q using QuotientGroup.induction_on with
          | _ k =>
            change quotientPointMap G N x hN (QuotientGroup.mk k * t) =
              quotientPointMap G N x hN (QuotientGroup.mk k)
            change quotientPointMap G N x hN (QuotientGroup.mk (k * (g⁻¹ * h))) = _
            rw [quotientPointMap_mk, quotientPointMap_mk, mul_smul, ht]
        · change QuotientGroup.mk g * t = QuotientGroup.mk h
          change QuotientGroup.mk (g * (g⁻¹ * h)) = QuotientGroup.mk h
          simp

theorem connectedMap_surjective {X Y : BSet G} (hX : IsConn G X)
    (hY : IsConn G Y) (f : X ⟶ Y) : Function.Surjective f.1 := by
  obtain ⟨x⟩ := hX.1
  intro y
  obtain ⟨σ, hσ⟩ := hY.2 (f.1 x) y
  exact ⟨σ • x, by rw [f.2, hσ]⟩

theorem actionKernel_le_of_surjective {X Y : BSet G} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : actionKernel G X ≤ actionKernel G Y := by
  intro σ hσ
  have hfix : ∀ x : X.carrier, σ • x = x := by
    simpa [actionKernel, MonoidHom.mem_ker, Equiv.Perm.ext_iff] using hσ
  change (MulAction.toPermHom G Y.carrier) σ = 1
  apply Equiv.Perm.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact (f.2 σ x).symm.trans (congrArg f.1 (hfix x))

theorem commonActionKernel_antitone {X Y : BSet G}
    {c d : NormCover G Y} (h : c ≤ d) :
    commonActionKernel G d X ≤ commonActionKernel G c X := by
  obtain ⟨g, _⟩ := h
  have hg := connectedMap_surjective G d.galois.1 c.galois.1 g
  exact inf_le_inf_left _ (actionKernel_le_of_surjective G g hg)

theorem galoisCover_surjective {Y : BSet G} (c : NormCover G Y) :
    Function.Surjective c.map.1 :=
  connectedMap_surjective G c.galois.1 c.galois.2.1 c.map

/-- A point of a Galois cover above a specified point of its base. -/
noncomputable def NormCover.pointAbove {Y : BSet G} (c : NormCover G Y)
    (y : Y.carrier) : c.source.carrier :=
  Classical.choose (galoisCover_surjective G c y)

theorem NormCover.map_pointAbove {Y : BSet G} (c : NormCover G Y)
    (y : Y.carrier) : c.map.1 (c.pointAbove G y) = y :=
  Classical.choose_spec (galoisCover_surjective G c y)

/-- The canonical normal cover refining a given target cover after base change
along `f`. Its subgroup fixes both `X` and the target cover pointwise. -/
noncomputable def pushCover {X Y : BSet G} (_f : X ⟶ Y) (hX : IsConn G X)
    (c : NormCover G Y) : NormCover G X :=
  let x := Classical.choice hX.1
  let N := commonActionKernel G c X
  let hOpen := commonActionKernel_isOpen G c
  let hN := commonActionKernel_le_stabilizer_left G c x
  { source := quotObj G N hOpen
    map := quotientPointMor G N hOpen x hN
    galois := quotientPointMor_isGalois G N hOpen hX x hN }

theorem pushCover_monotone {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) : Monotone (pushCover G f hX) := by
  intro c d hcd
  let hN := commonActionKernel_antitone G (X := X) hcd
  let g : (pushCover G f hX d).source ⟶ (pushCover G f hX c).source :=
    ⟨QuotientGroup.map _ _ (MonoidHom.id G) hN, by
      intro σ q
      induction q using QuotientGroup.induction_on with
      | _ τ =>
        change QuotientGroup.mk (σ * τ) = QuotientGroup.mk (σ * τ)
        rfl⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change τ • Classical.choice hX.1 = τ • Classical.choice hX.1
    rfl

noncomputable def pushCoverFactor {X Y : BSet G} (f : X ⟶ Y) (hX : IsConn G X)
    (c : NormCover G Y) : (pushCover G f hX c).source ⟶ c.source :=
  quotientPointMor G (commonActionKernel G c X)
    (commonActionKernel_isOpen G c)
    (c.pointAbove G (f.1 (Classical.choice hX.1)))
    (commonActionKernel_le_stabilizer_right G c _)

theorem pushCoverFactor_comm {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (c : NormCover G Y) :
    pushCoverFactor G f hX c ≫ c.map = (pushCover G f hX c).map ≫ f := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change c.map.1 (τ • c.pointAbove G (f.1 (Classical.choice hX.1))) =
      f.1 (τ • Classical.choice hX.1)
    rw [c.map.2, f.2, c.map_pointAbove]

/-- A canonical compatible choice of source Galois covers for pushing along
any morphism with connected source. -/
noncomputable def canonicalPushRefinement {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) : NormCoverPushRefinement G f where
  index := pushCover G f hX
  index_mono := pushCover_monotone G f hX
  factor := pushCoverFactor G f hX
  factor_comm := pushCoverFactor_comm G f hX

/-- A geometric refinement makes `A.push f` compatible with norm quotient
systems, because norm images factor through norm images. -/
def normPushSystemHom (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)
    (r : NormCoverPushRefinement G f) :
    QuotientSystem.Hom (normQuotientSystem G A X) (normQuotientSystem G A Y) where
  index := r.index
  index_mono := r.index_mono
  map := A.push f
  respects := by
    intro c
    change (A.push (r.index c).map).range ≤
      ((A.push c.map).range).comap (A.push f)
    rintro b ⟨a, rfl⟩
    change A.push f (A.push (r.index c).map a) ∈ (A.push c.map).range
    refine ⟨A.push (r.factor c) a, ?_⟩
    have h := congrArg (fun m => A.push m) (r.factor_comm c)
    change A.push (r.factor c ≫ c.map) = A.push ((r.index c).map ≫ f) at h
    rw [A.push_comp, A.push_comp] at h
    exact congrArg (fun m => m a) h

/-- The induced push on completed norm quotients. -/
def normCompletionPush (A : GModulation G) {X Y : BSet G} (f : X ⟶ Y)
    (r : NormCoverPushRefinement G f) :
    normCompletion G A X →+ normCompletion G A Y :=
  (normPushSystemHom G A f r).completion

theorem normCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (r : NormCoverPushRefinement G f) (a : A.obj X) :
    normCompletionPush G A f r (normCompletionMap G A X a) =
      normCompletionMap G A Y (A.push f a) :=
  (normPushSystemHom G A f r).completion_toCompletion a

/-- Push on norm completions for a map whose source is connected, using the
canonical cover refinement constructed above. -/
noncomputable def canonicalNormCompletionPush (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) :
    normCompletion G A X →+ normCompletion G A Y :=
  normCompletionPush G A f (canonicalPushRefinement G f hX)

theorem canonicalNormCompletionPush_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (a : A.obj X) :
    canonicalNormCompletionPush G A f hX (normCompletionMap G A X a) =
      normCompletionMap G A Y (A.push f a) :=
  normCompletionPush_map G A f (canonicalPushRefinement G f hX) a

/-- The diagonal action on a fibre product of finite `G`-sets. -/
@[reducible] def fiberAction {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    MulAction G {p : X.carrier × Z.carrier // f.1 p.1 = d.1 p.2} :=
  { smul := fun σ p => ⟨(σ • p.1.1, σ • p.1.2), by
        change f.1 (σ • p.1.1) = d.1 (σ • p.1.2)
        rw [f.2 σ p.1.1, d.2 σ p.1.2, p.2]⟩
    one_smul := by
      intro p
      apply Subtype.ext
      change (1 • p.1.1, 1 • p.1.2) = p.1
      simp
    mul_smul := by
      intro σ τ p
      apply Subtype.ext
      change ((σ * τ) • p.1.1, (σ * τ) • p.1.2) =
        (σ • (τ • p.1.1), σ • (τ • p.1.2))
      simp [mul_smul] }

/-- The finite continuous `G`-set underlying a pullback in `B(G)`. -/
def fiberObj {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) : BSet G where
  carrier := {p : X.carrier × Z.carrier // f.1 p.1 = d.1 p.2}
  fin := inferInstance
  act := fiberAction G f d
  cont := by
    letI := fiberAction G f d
    intro p
    have hset : {σ : G | σ • p = p} =
        {σ : G | σ • p.1.1 = p.1.1} ∩ {σ : G | σ • p.1.2 = p.1.2} := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨congrArg (fun z => z.1.1) h, congrArg (fun z => z.1.2) h⟩
      · rintro ⟨h₁, h₂⟩
        apply Subtype.ext
        exact Prod.ext h₁ h₂
    rw [hset]
    exact (X.cont p.1.1).inter (Z.cont p.1.2)

def fiberPr1 {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    fiberObj G f d ⟶ X :=
  ⟨fun p => p.1.1, fun _ _ => rfl⟩

def fiberPr2 {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    fiberObj G f d ⟶ Z :=
  ⟨fun p => p.1.2, fun _ _ => rfl⟩

theorem fiberObj_cartesian {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    IsCartesianSq G X Y (fiberObj G f d) Z
      (fiberPr1 G f d) (fiberPr2 G f d) f d := by
  constructor
  · exact fun p => p.2
  · intro x z h
    refine ⟨⟨(x, z), h⟩, ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    apply Subtype.ext
    exact Prod.ext hp.1 hp.2

/-- If `N` fixes a finite `G`-set pointwise, its `G`-action factors through
the quotient group `G/N`. -/
@[reducible] def quotientAction (N : Subgroup G) [N.Normal] (X : BSet G)
    (hN : N ≤ actionKernel G X) : MulAction (G ⧸ N) X.carrier where
  smul q x := quotientPointMap G N x
    (hN.trans (actionKernel_le_stabilizer G X x)) q
  one_smul x := by
    change quotientPointMap G N x _ (QuotientGroup.mk (1 : G)) = x
    rw [quotientPointMap_mk, one_smul]
  mul_smul q r x := by
    induction q using QuotientGroup.induction_on with
    | _ g =>
      induction r using QuotientGroup.induction_on with
      | _ h =>
        change quotientPointMap G N x _ (QuotientGroup.mk (g * h)) =
          quotientPointMap G N (h • x) _ (QuotientGroup.mk g)
        rw [quotientPointMap_mk, quotientPointMap_mk, mul_smul]

theorem quotientAction_mk (N : Subgroup G) [N.Normal] (X : BSet G)
    (hN : N ≤ actionKernel G X) (g : G) (x : X.carrier) :
    letI := quotientAction G N X hN
    (QuotientGroup.mk g : G ⧸ N) • x = g • x := rfl

theorem quotientAction_map (N : Subgroup G) [N.Normal] {X Y : BSet G}
    (hX : N ≤ actionKernel G X) (hY : N ≤ actionKernel G Y)
    (f : X ⟶ Y) (q : G ⧸ N) (x : X.carrier) :
    letI := quotientAction G N X hX
    letI := quotientAction G N Y hY
    f.1 (q • x) = q • f.1 x := by
  induction q using QuotientGroup.induction_on with
  | _ g => exact f.2 g x

/-- A regular quotient `G/N` trivializes any Galois cover `c` whose source
and base are fixed pointwise by `N`. -/
noncomputable def quotientCoverLift {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (x : X.carrier) (q : G ⧸ N) : c.source.carrier := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  exact q • c.pointAbove G (q⁻¹ • x)

theorem quotientCoverLift_map {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (x : X.carrier) (q : G ⧸ N) :
    c.map.1 (quotientCoverLift G c N hX hC x q) = x := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  change c.map.1 (q • c.pointAbove G (q⁻¹ • x)) = x
  rw [quotientAction_map G N hC hX c.map q,
    c.map_pointAbove, smul_smul, mul_inv_cancel, one_smul]

theorem quotientCoverLift_smul {X : BSet G} (c : NormCover G X)
    (N : Subgroup G) [N.Normal]
    (hX : N ≤ actionKernel G X) (hC : N ≤ actionKernel G c.source)
    (σ : G) (x : X.carrier) (q : G ⧸ N) :
    quotientCoverLift G c N hX hC (σ • x) ((QuotientGroup.mk σ) * q) =
      σ • quotientCoverLift G c N hX hC x q := by
  letI := quotientAction G N X hX
  letI := quotientAction G N c.source hC
  have hnorm : ((QuotientGroup.mk σ : G ⧸ N) * q)⁻¹ • (σ • x) = q⁻¹ • x := by
    rw [mul_inv_rev, mul_smul]
    change q⁻¹ • ((QuotientGroup.mk σ : G ⧸ N)⁻¹ •
      ((QuotientGroup.mk σ : G ⧸ N) • x)) = q⁻¹ • x
    rw [inv_smul_smul]
  change ((QuotientGroup.mk σ : G ⧸ N) * q) •
      c.pointAbove G (((QuotientGroup.mk σ : G ⧸ N) * q)⁻¹ • (σ • x)) =
    σ • (q • c.pointAbove G (q⁻¹ • x))
  rw [hnorm, mul_smul, quotientAction_mk]

/-- A regular Galois cover of `Y` whose kernel trivializes a fixed Galois
cover `c` of `X`. -/
noncomputable def pullCover {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) : NormCover G Y :=
  let x := Classical.choice hX.1
  let N := commonActionKernel G c X
  let hOpen := commonActionKernel_isOpen G c
  let hN : N ≤ MulAction.stabilizer G (f.1 x) := by
    intro σ hσ
    have hx := commonActionKernel_le_stabilizer_left G c x hσ
    change σ • f.1 x = f.1 x
    rw [← f.2 σ x, hx]
  { source := quotObj G N hOpen
    map := quotientPointMor G N hOpen (f.1 x) hN
    galois := quotientPointMor_isGalois G N hOpen hY (f.1 x) hN }

theorem pullCover_monotone {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) :
    Monotone (pullCover G f hX hY) := by
  intro c d hcd
  let hN := commonActionKernel_antitone G (X := X) hcd
  let g : (pullCover G f hX hY d).source ⟶ (pullCover G f hX hY c).source :=
    ⟨QuotientGroup.map _ _ (MonoidHom.id G) hN, by
      intro σ q
      induction q using QuotientGroup.induction_on with
      | _ τ =>
        change QuotientGroup.mk (σ * τ) = QuotientGroup.mk (σ * τ)
        rfl⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | _ τ =>
    change τ • f.1 (Classical.choice hX.1) =
      τ • f.1 (Classical.choice hX.1)
    rfl

/-- The equivariant lift from the pullback of the regular cover to `c`. -/
noncomputable def pullFiberLift {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) :
    fiberObj G f (pullCover G f hX hY c).map ⟶ c.source :=
  ⟨fun p => quotientCoverLift G c (commonActionKernel G c X)
      inf_le_left inf_le_right p.1.1 p.1.2, by
    intro σ p
    exact quotientCoverLift_smul G c (commonActionKernel G c X)
      inf_le_left inf_le_right σ p.1.1 p.1.2⟩

theorem pullFiberLift_comm {X Y : BSet G} (f : X ⟶ Y)
    (hX : IsConn G X) (hY : IsConn G Y) (c : NormCover G X) :
    pullFiberLift G f hX hY c ≫ c.map =
      fiberPr1 G f (pullCover G f hX hY c).map := by
  apply Subtype.ext
  funext p
  exact quotientCoverLift_map G c (commonActionKernel G c X)
    inf_le_left inf_le_right p.1.1 p.1.2

theorem fiberObj_cartesian_swap {X Y Z : BSet G} (f : X ⟶ Y) (d : Z ⟶ Y) :
    IsCartesianSq G Z Y (fiberObj G f d) X
      (fiberPr2 G f d) (fiberPr1 G f d) d f := by
  constructor
  · exact fun p => p.2.symm
  · intro z x h
    refine ⟨⟨(x, z), h.symm⟩, ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    apply Subtype.ext
    exact Prod.ext hp.2 hp.1

/-- The actual pull map on the norm quotient systems, built from the regular
cover and the Cartesian square above. -/
noncomputable def normPullSystemHom (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) :
    QuotientSystem.Hom (normQuotientSystem G A Y) (normQuotientSystem G A X) where
  index := pullCover G f hX hY
  index_mono := pullCover_monotone G f hX hY
  map := A.pull f
  respects := by
    intro c
    let d := pullCover G f hX hY c
    let W := fiberObj G f d.map
    let prX := fiberPr1 G f d.map
    let prZ := fiberPr2 G f d.map
    let lift := pullFiberLift G f hX hY c
    change (A.push d.map).range ≤ ((A.push c.map).range).comap (A.pull f)
    rintro b ⟨a, rfl⟩
    have hm := A.mackey prZ prX d.map f (fiberObj_cartesian_swap G f d.map)
    change (A.push prX).comp (A.pull prZ) =
      (A.pull f).comp (A.push d.map) at hm
    refine ⟨A.push lift (A.pull prZ a), ?_⟩
    have hfactor : lift ≫ c.map = prX := pullFiberLift_comm G f hX hY c
    have hpush := congrArg (fun m => A.push m) hfactor
    change A.push (lift ≫ c.map) = A.push prX at hpush
    rw [A.push_comp] at hpush
    exact (congrArg (fun m => m (A.pull prZ a)) hpush).trans
      (congrArg (fun m => m a) hm)

/-- Pull on connected norm completions, obtained without supplied cover data. -/
noncomputable def canonicalNormCompletionPull (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) :
    normCompletion G A Y →+ normCompletion G A X :=
  (normPullSystemHom G A f hX hY).completion

theorem canonicalNormCompletionPull_map (A : GModulation G) {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (hY : IsConn G Y) (a : A.obj Y) :
    canonicalNormCompletionPull G A f hX hY (normCompletionMap G A Y a) =
      normCompletionMap G A X (A.pull f a) :=
  (normPullSystemHom G A f hX hY).completion_toCompletion a

/-- Identification of a proposed completion modulation with compatible
families of norm quotient classes, including its pull and push operations on
connected objects. -/
def IsUniversalNormCompletion (A Ahat : GModulation G)
    (cmpl : GModulationHom G A Ahat) : Prop :=
  ∃ e : ∀ (X : BSet G), IsConn G X →
      Ahat.obj X ≃+ normCompletion G A X,
    (∀ (X : BSet G) (hX : IsConn G X) (a : A.obj X),
      e X hX (cmpl.app X a) = normCompletionMap G A X a) ∧
    (∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
      (f : X ⟶ Y) (a : Ahat.obj Y),
      e X hX (Ahat.pull f a) =
        canonicalNormCompletionPull G A f hX hY (e Y hY a)) ∧
    (∀ (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
      (f : X ⟶ Y) (a : Ahat.obj X),
      e Y hY (Ahat.push f a) =
        canonicalNormCompletionPush G A f hX (e X hX a))
end IV_6_ex20

end Sec6B

end LeanNTBench.ClassField

end

/- Inlined from Common/ClassField/OrbitDoubleFunctor.lean. -/
section

/-! Concrete orbit-category data for Neukirch IV.6 Exercise 11, pp. 307–308.
Maps are the actual equivariant maps of finite coset spaces. Functoriality
and inverse compatibility are data; extension to arbitrary finite G-sets
is not part of this module. -/
namespace LeanNTBench.ClassField
namespace OrbitFunctor
open CategoryTheory
open Sec6B.IV_6_common
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

abbrev orbit (U : OpenSubgroup G) : BSet G := quotObj G U.toSubgroup U.isOpen

/-- The literal projection of coset spaces. -/
def projection (U V : OpenSubgroup G) (h : U ≤ V) : orbit G U ⟶ orbit G V :=
  ⟨fun q => Quotient.liftOn' q (fun g => (QuotientGroup.mk g : G ⧸ V.toSubgroup))
    (fun _ _ hq => QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hq))),
    fun _ q => by induction q using QuotientGroup.induction_on; rfl⟩

/-- Conjugation preserves open subgroups. -/
def conjugate (s : G) (U : OpenSubgroup G) : OpenSubgroup G where
  carrier := {g | s⁻¹ * g * s ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change s⁻¹ * (a * b) * s ∈ U
    have he : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    rw [he]
    exact U.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change s⁻¹ * a⁻¹ * s ∈ U
    have he : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
    rw [he]
    exact U.inv_mem ha
  isOpen' := U.isOpen.preimage (by fun_prop)

/-- The canonical G-map gU ↦ g s⁻¹ (s U s⁻¹). -/
def conjugation (s : G) (U : OpenSubgroup G) : orbit G U ⟶ orbit G (conjugate G s U) :=
  ⟨fun q => Quotient.liftOn' q
    (fun g => (QuotientGroup.mk (g * s⁻¹) : G ⧸ (conjugate G s U).toSubgroup))
    (fun a b hq => by
      apply QuotientGroup.eq.mpr
      change s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s ∈ U
      have he : s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s = a⁻¹ * b := by group
      rw [he]
      exact QuotientGroup.leftRel_apply.mp hq),
    fun g q => by
      induction q using QuotientGroup.induction_on with | _ x =>
        change QuotientGroup.mk (g * x * s⁻¹) = QuotientGroup.mk (g * (x * s⁻¹))
        rw [mul_assoc]⟩

omit [CompactSpace G] in
theorem conjugate_inf_le (s : G) (U V : OpenSubgroup G) :
    conjugate G s (V ⊓ conjugate G s⁻¹ U) ≤ U := by
  intro x hx
  have h : s * (s⁻¹ * x * s) * s⁻¹ ∈ U := by
    simpa [conjugate] using hx.2
  simpa [mul_assoc] using h

/-- A pair of functors on the actual orbit category, with their common
objects and inverse compatibility on isomorphisms. The latter is the
c-star/c-Res inverse compatibility already required by the previous interface.
Functor laws apply to every equivariant coset map, so equal descriptions
of a projection/conjugation composite cannot receive unrelated operators. -/
structure DoubleFunctor where
  obj : OpenSubgroup G → AddCommGrpCat.{u}
  push : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj U →+ obj V)
  pull : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj V →+ obj U)
  push_id : ∀ U, push (𝟙 (orbit G U)) = AddMonoidHom.id _
  pull_id : ∀ U, pull (𝟙 (orbit G U)) = AddMonoidHom.id _
  push_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), push (f ≫ g) = (push g).comp (push f)
  pull_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), pull (f ≫ g) = (pull f).comp (pull g)
  inverse : ∀ {U V : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G U), f ≫ g = 𝟙 _ → g ≫ f = 𝟙 _ → pull f = push g

/-- A finite system of representatives for U\W/V. -/
def IsDoubleCosetRepresentatives (U W V : OpenSubgroup G) (R : Finset G) : Prop :=
  (∀ s ∈ R, s ∈ W) ∧
    ∀ w ∈ W, ∃! s : G, s ∈ R ∧ ∃ a ∈ U, ∃ b ∈ V, w = a * s * b

/-- The book's induction formula, using actual projection and conjugation
maps of coset spaces. This is a hypothesis of the extension exercise. -/
def HasInductionFormula (A : DoubleFunctor G) : Prop :=
  ∀ (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (R : Finset G),
    IsDoubleCosetRepresentatives G U W V R →
    (A.pull (projection G U W hUW)).comp (A.push (projection G V W hVW)) =
      ∑ s ∈ R,
        (A.push (projection G (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
          (conjugate_inf_le G s U V))).comp
          ((A.push (conjugation G s (V ⊓ conjugate G s⁻¹ U))).comp
            (A.pull (projection G (V ⊓ conjugate G s⁻¹ U) V inf_le_left)))

/-- Restriction of a modulation is identified with the supplied double
functor, on all orbit morphisms, not just selected presentations of maps. -/
def Extends (A : DoubleFunctor G) (B : GModulation G)
    (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U) : Prop :=
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G U)), e V (B.push f x) = A.push f (e U x)) ∧
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G V)), e U (B.pull f x) = A.pull f (e V x))

end OrbitFunctor
end LeanNTBench.ClassField

end

/- Inlined from .workspace/tmp/NT0301ConjugateFixedPrime.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Transport a fixed element to the conjugate open subgroup. -/
def actualFixedConjugate (s : G) (S : OpenSubgroup G) :
    Fixed (A := A) S →* Fixed (A := A) (OrbitFunctor.conjugate G s S) where
  toFun a := ⟨s • a.1, by
    intro t
    have ht : s⁻¹ * (t : G) * s ∈ S := t.2
    have ha := a.2 ⟨_, ht⟩
    calc
      (t : G) • (s • (a : A)) =
          s • ((s⁻¹ * (t : G) * s) • (a : A)) := by
            rw [← mul_smul, ← mul_smul]
            congr 1
            group
      _ = s • (a : A) := by rw [ha]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp [smul_mul']

@[simp] theorem actualFixedConjugate_coe (s : G) (S : OpenSubgroup G)
    (a : Fixed (A := A) S) :
    ((actualFixedConjugate s S a : Fixed (A := A)
      (OrbitFunctor.conjugate G s S)) : A) = s • (a : A) := rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The Frobenius fixed field of a conjugated positive lift is the conjugate
of the original fixed field. -/
theorem DworkFiniteLift.conjugate_fixedField
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree) :
    (F.conjugate s).fixedField hd_cont hd_surj =
      OrbitFunctor.conjugate G s.1 (F.fixedField hd_cont hd_surj) := by
  apply OpenSubgroup.ext
  intro x
  change x ∈ (Subgroup.zpowers (s.1 * F.lift.1 * s.1⁻¹) ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)).topologicalClosure ↔
    s.1⁻¹ * x * s.1 ∈ (Subgroup.zpowers F.lift.1 ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)).topologicalClosure
  let T : Subgroup G := Subgroup.zpowers F.lift.1 ⊔
    (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)
  let T' : Subgroup G := Subgroup.zpowers (s.1 * F.lift.1 * s.1⁻¹) ⊔
    (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)
  have hstable : ∀ y ∈ (L.toSubgroup ⊓ D.degree.toMonoidHom.ker),
      s.1 * y * s.1⁻¹ ∈ (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) := by
    intro y hy
    constructor
    · exact (Subgroup.normal_subgroupOf_iff hLH).mp
        (show (L.toSubgroup.subgroupOf H.toSubgroup).Normal from inferInstance)
        y s.1 hy.1 s.2
    · exact (inferInstance : D.degree.toMonoidHom.ker.Normal).conj_mem
        y hy.2 s.1
  have hstableInv : ∀ y ∈ (L.toSubgroup ⊓ D.degree.toMonoidHom.ker),
      s.1⁻¹ * y * s.1 ∈ (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) := by
    intro y hy
    constructor
    · simpa only [inv_inv] using
        (Subgroup.normal_subgroupOf_iff hLH).mp
          (show (L.toSubgroup.subgroupOf H.toSubgroup).Normal from inferInstance)
          y s.1⁻¹ hy.1 (H.inv_mem s.2)
    · simpa only [inv_inv] using
        (inferInstance : D.degree.toMonoidHom.ker.Normal).conj_mem
          y hy.2 s.1⁻¹
  have hforward : ∀ y ∈ T, s.1 * y * s.1⁻¹ ∈ T' := by
    let C : Subgroup G := {
      carrier := {y | s.1 * y * s.1⁻¹ ∈ T'}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simpa only [conj_mul] using T'.mul_mem ha hb
      inv_mem' := by
        intro a ha
        simpa only [conj_inv] using T'.inv_mem ha }
    have hC : T ≤ C := by
      apply sup_le
      · apply Subgroup.zpowers_le.mpr
        change s.1 * F.lift.1 * s.1⁻¹ ∈ T'
        exact (le_sup_left : Subgroup.zpowers _ ≤ T') (Subgroup.mem_zpowers _)
      · intro y hy
        exact (le_sup_right : (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ T') (hstable y hy)
    exact fun y hy => hC hy
  have hbackward : ∀ y ∈ T', s.1⁻¹ * y * s.1 ∈ T := by
    let C : Subgroup G := {
      carrier := {y | s.1⁻¹ * y * s.1 ∈ T}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change s.1⁻¹ * (a * b) * s.1 ∈ T
        convert T.mul_mem ha hb using 1 <;> group
      inv_mem' := by
        intro a ha
        change s.1⁻¹ * a⁻¹ * s.1 ∈ T
        convert T.inv_mem ha using 1 <;> group }
    have hC : T' ≤ C := by
      apply sup_le
      · apply Subgroup.zpowers_le.mpr
        change s.1⁻¹ * (s.1 * F.lift.1 * s.1⁻¹) * s.1 ∈ T
        have hF : F.lift.1 ∈ T :=
          (le_sup_left : Subgroup.zpowers F.lift.1 ≤ T) (Subgroup.mem_zpowers _)
        convert hF using 1 <;> group
      · intro y hy
        exact (le_sup_right : (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ T) (hstableInv y hy)
    exact fun y hy => hC hy
  constructor
  · intro hx
    have hy := map_mem_closure (IsTopologicalGroup.continuous_conj s.1⁻¹)
      hx (by intro y hy; simpa only [inv_inv] using hbackward y hy)
    simpa only [inv_inv] using hy
  · intro hx
    have hy := map_mem_closure (IsTopologicalGroup.continuous_conj s.1)
      hx hforward
    convert hy using 1 <;> group

end Neukirch_ANT_IV_5_Ex2.Parameterized


namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- Conjugation leaves the degree image, hence residue degree, unchanged. -/
theorem actual_residueDegree_conjugate (s : G) (S : OpenSubgroup G) :
    residueDegree d (OrbitFunctor.conjugate G s S) = residueDegree d S := by
  have hmap : (OrbitFunctor.conjugate G s S).toSubgroup.map d =
      S.toSubgroup.map d := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨s⁻¹ * x * s, hx, ?_⟩
      rw [map_mul, map_mul, map_inv]
      exact inv_mul_cancel_comm _ _
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨s * x * s⁻¹, ?_, ?_⟩
      · change s⁻¹ * (s * x * s⁻¹) * s ∈ S
        convert hx using 1 <;> group
      · rw [map_mul, map_mul, map_inv]
        exact mul_inv_cancel_comm _ _
  exact congrArg Subgroup.index hmap


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- An upper group action leaves an upper fixed element unchanged. -/
theorem actualFixedAction_upper_trivial (H : OpenSubgroup G)
    (s : H) (a : Fixed (A := A) H) :
    (s : G) • (a : A) = a := a.2 s

/-- The conjugate field remains inside an upper subgroup fixed by the
conjugating element. -/
theorem actual_conjugate_le_upper (H S : OpenSubgroup G) (hSH : S ≤ H)
    (s : H) : OrbitFunctor.conjugate G s.1 S ≤ H := by
  intro x hx
  have hs : s.1⁻¹ * x * s.1 ∈ H := hSH hx
  have hs' := H.mul_mem (H.mul_mem s.2 hs) (H.inv_mem s.2)
  convert hs' using 1 <;> group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301OpenNormConjugation.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Conjugation inside an open upper subgroup gives an automorphism of that
subgroup. -/
def actualUpperConjEquiv (H : OpenSubgroup G) (s : H) : H.toSubgroup ≃* H.toSubgroup :=
  MulAut.conj s


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

private theorem actualUpperConj_map_lower
    (H S : OpenSubgroup G) (hSH : S ≤ H) (s : H) :
    (S.toSubgroup.subgroupOf H.toSubgroup).map (actualUpperConjEquiv H s).toMonoidHom =
      (OrbitFunctor.conjugate G s.1 S).toSubgroup.subgroupOf H.toSubgroup := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change s.1⁻¹ * (s.1 * y.1 * s.1⁻¹) * s.1 ∈ S
    have hy' : y.1 ∈ S := hy
    convert hy' using 1 <;> group
  · intro hx
    let y : H.toSubgroup := (actualUpperConjEquiv H s).symm x
    have hy : y ∈ S.toSubgroup.subgroupOf H.toSubgroup := by
      change y.1 ∈ S
      have h := hx
      change s.1⁻¹ * x.1 * s.1 ∈ S at h
      convert h using 1 <;> group
    exact ⟨y, hy, by apply (actualUpperConjEquiv H s).apply_symm_apply⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

private noncomputable def actualUpperConjCosetEquiv
    (H S : OpenSubgroup G) (hSH : S ≤ H) (s : H) :
    (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) ≃
      (H.toSubgroup ⧸
        (OrbitFunctor.conjugate G s.1 S).toSubgroup.subgroupOf H.toSubgroup) :=
  Quotient.congr (actualUpperConjEquiv H s).toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    have hmap := actualUpperConj_map_lower H S hSH s
    change x⁻¹ * y ∈ S.toSubgroup.subgroupOf H.toSubgroup ↔
      ((actualUpperConjEquiv H s) x)⁻¹ *
        (actualUpperConjEquiv H s) y ∈
          (OrbitFunctor.conjugate G s.1 S).toSubgroup.subgroupOf H.toSubgroup
    rw [← hmap, ← map_inv, ← map_mul]
    constructor
    · intro h
      exact ⟨x⁻¹ * y, h, rfl⟩
    · rintro ⟨z, hz, heq⟩
      have hzxy : z = x⁻¹ * y :=
        (actualUpperConjEquiv H s).injective (by simpa using heq)
      simpa [hzxy] using hz)


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

private theorem actualUpperConjCosetEquiv_mk
    (H S : OpenSubgroup G) (hSH : S ≤ H) (s : H) (x : H.toSubgroup) :
    actualUpperConjCosetEquiv H S hSH s (QuotientGroup.mk x) =
      QuotientGroup.mk ((actualUpperConjEquiv H s) x) := rfl

private theorem actual_cosetAction_conjugate
    (H S : OpenSubgroup G) (hSH : S ≤ H) (s : H)
    (a : Fixed (A := A) S)
    (q : H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :
    cosetAction G A H.toSubgroup
        (OrbitFunctor.conjugate G s.1 S).toSubgroup
        (actual_conjugate_le_upper H S hSH s)
        (actualFixedConjugate s.1 S a)
        (actualUpperConjCosetEquiv H S hSH s q) =
      (s : G) • (cosetAction G A H.toSubgroup S.toSubgroup hSH a q) := by
  induction q using QuotientGroup.induction_on with
  | _ x =>
    rw [actualUpperConjCosetEquiv_mk]
    change (((actualUpperConjEquiv H s) x).1 : G) • ((s : G) • (a : A)) =
      (s : G) • ((x : G) • (a : A))
    rw [← mul_smul, ← mul_smul]
    congr 1
    change (s.1 * x.1 * s.1⁻¹) * s.1 = s.1 * x.1
    group


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Relative coset-product norms commute with conjugation inside the upper
subgroup; since the upper fixed element is s-fixed, the norms are equal. -/
theorem actual_openNorm_conjugate_eq
    (H S : OpenSubgroup G) (hSH : S ≤ H)
    (s : H) (a : Fixed (A := A) S) :
    openNorm (OrbitFunctor.conjugate G s.1 S) H
      (actual_conjugate_le_upper H S hSH s)
      (actualFixedConjugate s.1 S a) = openNorm S H hSH a := by
  letI : Finite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  letI : Finite (H.toSubgroup ⧸
      (OrbitFunctor.conjugate G s.1 S).toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      ((OrbitFunctor.conjugate G s.1 S).isOpen.preimage continuous_subtype_val)
  letI := Fintype.ofFinite
    (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup)
  letI := Fintype.ofFinite
    (H.toSubgroup ⧸
      (OrbitFunctor.conjugate G s.1 S).toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup
      (OrbitFunctor.conjugate G s.1 S).toSubgroup
      (actual_conjugate_le_upper H S hSH s)
      (actualFixedConjugate s.1 S a) =
    normValue G A H.toSubgroup S.toSubgroup hSH a
  unfold normValue
  have hprod := Fintype.prod_equiv
    (actualUpperConjCosetEquiv H S hSH s)
    (fun q => (s : G) • cosetAction G A H.toSubgroup S.toSubgroup hSH a q)
    (fun q => cosetAction G A H.toSubgroup
      (OrbitFunctor.conjugate G s.1 S).toSubgroup
      (actual_conjugate_le_upper H S hSH s)
      (actualFixedConjugate s.1 S a) q)
    (fun q => (actual_cosetAction_conjugate H S hSH s a q).symm)
  have hsmul : (∏ q : H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup,
      (s : G) • cosetAction G A H.toSubgroup S.toSubgroup hSH a q) =
      (s : G) • (∏ q : H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup,
        cosetAction G A H.toSubgroup S.toSubgroup hSH a q) := by
    simp only [Finset.smul_prod']
  rw [← hprod, hsmul]
  exact normValue_fixed G A H.toSubgroup S.toSubgroup hSH a s


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatePrimeNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The chosen prime at a Frobenius fixed field has a conjugate prime at
its conjugated lift's actual fixed field, with exactly the same norm in H. -/
theorem DworkFiniteLift.exists_conjugate_prime_same_norm
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    ∃ π' : Fixed (A := A) ((F.conjugate s).fixedField hd_cont hd_surj),
      v.normalizedHom hd_surj _ π' = Multiplicative.ofAdd (1 : ZP P) ∧
      openNorm _ H ((F.conjugate s).fixedField_le hd_cont hd_surj) π' =
        openNorm _ H (F.fixedField_le hd_cont hd_surj)
          (F.chosenPrime hd_cont hd_surj v) := by
  let S := F.fixedField hd_cont hd_surj
  let T := (F.conjugate s).fixedField hd_cont hd_surj
  have hT : T = OrbitFunctor.conjugate G s.1 S :=
    F.conjugate_fixedField s hd_cont hd_surj
  let π : Fixed (A := A) S := F.chosenPrime hd_cont hd_surj v
  let πc : Fixed (A := A) T :=
    cast (congrArg (fun U : OpenSubgroup G => (Fixed (A := A) U : Type _)) hT.symm)
      (actualFixedConjugate s.1 S π)
  refine ⟨πc, ?_, ?_⟩
  · apply zp_pow_injective (residueDegree_ne_zero hd_surj T)
    change (v.normalizedHom hd_surj T πc) ^ residueDegree D.degree.toMonoidHom T =
      (Multiplicative.ofAdd (1 : ZP P)) ^ residueDegree D.degree.toMonoidHom T
    have hspec := v.normalizedValue_spec T πc
    change (v.normalizedHom hd_surj T πc) ^
      residueDegree D.degree.toMonoidHom T =
        v.valuation (openNorm T ⊤ le_top πc) at hspec
    rw [hspec]
    have hdeg : residueDegree D.degree.toMonoidHom T =
        residueDegree D.degree.toMonoidHom S := by
      rw [hT]
      exact actual_residueDegree_conjugate (d := D.degree.toMonoidHom) s.1 S
    have hnormTop : openNorm T ⊤ le_top πc = openNorm S ⊤ le_top π := by
      let U := OrbitFunctor.conjugate G s.1 S
      have hnormH := actual_openNorm_conjugate_eq H S
        (F.fixedField_le hd_cont hd_surj) s π
      have htransport : ∀ (T' : OpenSubgroup G) (e : U = T')
          (hUH : U ≤ H) (hT'H : T' ≤ H)
          (x : Fixed (A := A) U),
          openNorm T' H hT'H
            (cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) e) x) =
            openNorm U H hUH x := by
        intro T' e hUH hT'H x
        cases e
        rfl
      have hnormT : openNorm T H ((F.conjugate s).fixedField_le hd_cont hd_surj)
          πc = openNorm S H (F.fixedField_le hd_cont hd_surj) π :=
        (htransport T hT.symm
          (actual_conjugate_le_upper H S (F.fixedField_le hd_cont hd_surj) s)
          ((F.conjugate s).fixedField_le hd_cont hd_surj)
          (actualFixedConjugate s.1 S π)).trans hnormH
      calc
        openNorm T ⊤ le_top πc = openNorm H ⊤ le_top
            (openNorm T H ((F.conjugate s).fixedField_le hd_cont hd_surj)
              πc) := (actual_openNorm_trans_apply T H ⊤
                ((F.conjugate s).fixedField_le hd_cont hd_surj) le_top πc).symm
        _ = openNorm H ⊤ le_top
            (openNorm S H (F.fixedField_le hd_cont hd_surj) π) := by rw [hnormT]
        _ = openNorm S ⊤ le_top π := actual_openNorm_trans_apply S H ⊤
          (F.fixedField_le hd_cont hd_surj) le_top π
    rw [hnormTop, ← v.normalizedValue_spec S π, hdeg]
    exact congrArg (fun x : Multiplicative (ZP P) =>
      x ^ residueDegree D.degree.toMonoidHom S)
      (F.chosenPrime_valuation hd_cont hd_surj v)
  · let U := OrbitFunctor.conjugate G s.1 S
    have hnorm : openNorm U H (actual_conjugate_le_upper H S
        (F.fixedField_le hd_cont hd_surj) s)
        (actualFixedConjugate s.1 S π) =
      openNorm S H (F.fixedField_le hd_cont hd_surj) π :=
        actual_openNorm_conjugate_eq H S
          (F.fixedField_le hd_cont hd_surj) s π
    have htransport : ∀ (T' : OpenSubgroup G) (e : U = T')
        (hUH : U ≤ H) (hT'H : T' ≤ H)
        (x : Fixed (A := A) U),
        openNorm T' H hT'H
          (cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) e) x) =
          openNorm U H hUH x := by
      intro T' e hUH hT'H x
      cases e
      rfl
    exact (htransport T hT.symm
      (actual_conjugate_le_upper H S (F.fixedField_le hd_cont hd_surj) s)
      ((F.conjugate s).fixedField_le hd_cont hd_surj)
      (actualFixedConjugate s.1 S π)).trans hnorm

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301FrobeniusPowerProduct.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField
open scoped BigOperators

variable {B : Type*} [CommGroup B]

/-- Multiplicative Frobenius orbit product. -/
def actualPowerProduct (F : B →* B) (n : ℕ) (x : B) : B :=
  ∏ i ∈ Finset.range n, (F : B → B)^[i] x

@[simp] theorem actualPowerProduct_zero (F : B →* B) (x : B) :
    actualPowerProduct F 0 x = 1 := by simp [actualPowerProduct]

@[simp] theorem actualPowerProduct_succ (F : B →* B) (n : ℕ) (x : B) :
    actualPowerProduct F (n + 1) x =
      actualPowerProduct F n x * (F : B → B)^[n] x := by
  simp [actualPowerProduct, Finset.prod_range_succ]

/-- The Frobenius coboundary of an orbit product telescopes. -/
theorem actualPowerProduct_coboundary (F : B →* B) (n : ℕ) (x : B) :
    F (actualPowerProduct F n x) * (actualPowerProduct F n x)⁻¹ =
      (F : B → B)^[n] x * x⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [actualPowerProduct_succ, map_mul]
      rw [show (F : B → B)^[n + 1] x = F ((F : B → B)^[n] x) by
        simp [Function.iterate_succ_apply']]
      calc
        F (actualPowerProduct F n x) * F ((F : B → B)^[n] x) *
            (actualPowerProduct F n x * (F : B → B)^[n] x)⁻¹ =
          (F (actualPowerProduct F n x) * (actualPowerProduct F n x)⁻¹) *
            (F ((F : B → B)^[n] x) * ((F : B → B)^[n] x)⁻¹) := by
              simp only [mul_inv_rev]
              ac_rfl
        _ = ((F : B → B)^[n] x * x⁻¹) *
            (F ((F : B → B)^[n] x) * ((F : B → B)^[n] x)⁻¹) := by rw [ih]
        _ = F ((F : B → B)^[n] x) * x⁻¹ := by
              calc
                ((F : B → B)^[n] x * x⁻¹) *
                    (F ((F : B → B)^[n] x) * ((F : B → B)^[n] x)⁻¹) =
                  (x⁻¹ * F ((F : B → B)^[n] x)) *
                    (((F : B → B)^[n] x) * ((F : B → B)^[n] x)⁻¹) := by ac_rfl
                _ = F ((F : B → B)^[n] x) * x⁻¹ := by simp [mul_comm]

/-- Multiplicative three-term correction identity at a common finite stage. -/
theorem actualThreeCorrectionIdentity
    (T₁ T₄ : B →* B) (p₁ p₃ p₄ : B) :
    (T₄ p₄ * p₄⁻¹) * (T₁ p₁ * p₁⁻¹) *
      (p₃ * (T₄ (T₁ p₃))⁻¹) =
      (T₄ (p₄ * p₃⁻¹) * (p₄ * p₃⁻¹)⁻¹) *
      (T₁ (p₁ * p₃⁻¹) * (p₁ * p₃⁻¹)⁻¹) *
      (T₄ (p₃ * (T₁ p₃)⁻¹) * (p₃ * (T₁ p₃)⁻¹)⁻¹) := by
  simp only [map_mul, map_inv, mul_inv_rev]
  symm
  calc
    _ = ((T₄ p₄ * p₄⁻¹) * (T₁ p₁ * p₁⁻¹) *
        (p₃ * (T₄ (T₁ p₃))⁻¹)) *
        ((T₄ p₃)⁻¹ * T₄ p₃) *
        ((T₁ p₃)⁻¹ * T₁ p₃) * (p₃⁻¹ * p₃) := by
          simp only [inv_inv]
          ac_rfl
    _ = _ := by simp


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Every point in a finite normal orbit has the same upper norm. -/
theorem actual_openNorm_fixedAction_iterate
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    openNorm W H hWH
      ((actualFixedAction H W hWH hnormal g : Fixed (A := A) W →
        Fixed (A := A) W)^[n] a) = openNorm W H hWH a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (actual_openNorm_fixedAction H W hWH hnormal g _).trans ih

/-- The upper norm of a finite Frobenius orbit product is a power. -/
theorem actual_openNorm_powerProduct
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    openNorm W H hWH
      (actualPowerProduct (actualFixedAction H W hWH hnormal g) n a) =
      (openNorm W H hWH a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [actualPowerProduct_succ, map_mul, ih,
        actual_openNorm_fixedAction_iterate H W hWH hnormal g n a, pow_succ]

/-- A finite Frobenius coboundary has trivial upper norm. -/
theorem actual_openNorm_powerProduct_coboundary
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    openNorm W H hWH
      (actualFixedAction H W hWH hnormal g
        (actualPowerProduct (actualFixedAction H W hWH hnormal g) n a) *
        (actualPowerProduct (actualFixedAction H W hWH hnormal g) n a)⁻¹) = 1 := by
  rw [map_mul, map_inv,
    actual_openNorm_fixedAction H W hWH hnormal g]
  exact mul_inv_cancel _

variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

/-- The normalized valuation is constant along a normal fixed-field orbit. -/
theorem actual_normalizedHom_fixedAction_iterate
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    v.normalizedHom hd W
      ((actualFixedAction H W hWH hnormal g : Fixed (A := A) W →
        Fixed (A := A) W)^[n] a) = v.normalizedHom hd W a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (actual_normalizedHom_fixedAction hd v H W hWH hnormal g _).trans ih

theorem actual_normalizedHom_powerProduct
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    v.normalizedHom hd W
      (actualPowerProduct (actualFixedAction H W hWH hnormal g) n a) =
      (v.normalizedHom hd W a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [actualPowerProduct_succ, map_mul, ih,
        actual_normalizedHom_fixedAction_iterate hd v H W hWH hnormal g n a,
        pow_succ]

theorem actual_powerProduct_unit
    (hd : Function.Surjective d) (v : BasePValuation (A := A) P d)
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : actualFiniteUnitSubgroup hd v W) :
    actualPowerProduct (actualFixedAction H W hWH hnormal g) n a.1 ∈
      actualFiniteUnitSubgroup hd v W := by
  change v.normalizedHom hd W
    (actualPowerProduct (actualFixedAction H W hWH hnormal g) n a.1) = 1
  rw [actual_normalizedHom_powerProduct hd v H W hWH hnormal g n a.1, a.2]
  exact one_pow _


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugateNormClass.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Conjugating a positive Frobenius lift preserves its finite norm class. -/
theorem DworkFiniteLift.normClassValue_conjugate
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ r : ℕ, r.Prime → r ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = r) :
    (F.conjugate s).normClassValue hd_cont hd_surj v =
      F.normClassValue hd_cont hd_surj v := by
  let Fc := F.conjugate s
  let S := F.fixedField hd_cont hd_surj
  let T := Fc.fixedField hd_cont hd_surj
  obtain ⟨πc, hπc, hnormπc⟩ :=
    F.exists_conjugate_prime_same_norm s hd_cont hd_surj v
  have hnormal : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
    intro g hg x hx
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g hx hg
  have hs : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index :=
    relativeIndex_hasPrimeSupport hproP H L hLH
  have hI : T.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup :=
    Fc.fixedField_inertia_le_lower hd_cont hd_surj hs
  let k := (Fc.exponent * D.residueDegree H.toSubgroup) /
    D.residueDegree T.toSubgroup
  have hval : ((v.toPValuation hd_surj).valuation T (πc ^ k)) ^
      D.residueDegree T.toSubgroup = D.degree Fc.lift.1 := by
    rw [map_pow]
    change ((v.normalizedHom hd_surj T πc) ^ k) ^
      D.residueDegree T.toSubgroup = D.degree Fc.lift.1
    rw [hπc, ← pow_mul,
      Nat.div_mul_cancel (Fc.fixedField_residueDegree_dvd_raw hd_cont hd_surj)]
    change (Multiplicative.ofAdd ((1 : ℕ) : ZP P)) ^
      (Fc.exponent * D.residueDegree H.toSubgroup) = D.degree Fc.lift.1
    rw [← zp_positive_eq_pow_one P]
    simpa [zpIntegralTarget, IntegralDegreeTarget.positive] using Fc.raw_degree.symm
  have hclass := Fc.normClassValue_eq_of_valuation hd_cont hd_surj v hc
    hnormal hI (πc ^ k) hval
  rw [hclass]
  change (QuotientGroup.mk (openNorm T H (Fc.fixedField_le hd_cont hd_surj)
    (πc ^ k)) : Fixed (A := A) H ⧸ (openNorm L H hLH).range) =
    QuotientGroup.mk (openNorm S H (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v))
  have hk : k = (F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree S.toSubgroup := by
    change (Fc.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree T.toSubgroup = _
    rw [DworkFiniteLift.conjugate_exponent]
    have hdeg : D.residueDegree T.toSubgroup = D.residueDegree S.toSubgroup := by
      rw [show T = OrbitFunctor.conjugate G s.1 S from
        F.conjugate_fixedField s hd_cont hd_surj]
      exact actual_residueDegree_conjugate
        (d := D.degree.toMonoidHom) s.1 S
    rw [hdeg]
  rw [map_pow, hnormπc, hk]
  simp only [DworkFiniteLift.targetPrime, map_pow]
  rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugateCommonStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- At a normal common stage, conjugating a prime agrees with the upper
Galois action after inclusion. -/
theorem actualFixedInclusion_conjugate_eq_action
    (H W S : OpenSubgroup G) (hWH : W ≤ H)
    (hWS : W ≤ S)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (s : H) (a : Fixed (A := A) S) :
    actualFixedInclusion W (OrbitFunctor.conjugate G s.1 S)
      (by
        intro x hx
        have h := hnormal (s⁻¹) (H.inv_mem s.2) x hx
        exact hWS (by simpa only [inv_inv] using h))
      (actualFixedConjugate s.1 S a) =
      actualFixedAction H W hWH hnormal s (actualFixedInclusion W S hWS a) := by
  apply Subtype.ext
  rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugateLiftCommonStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

private theorem actualFixed_cast_coe
    (S T : OpenSubgroup G) (e : S = T) (a : Fixed (A := A) S) :
    ((cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) e) a :
      Fixed (A := A) T) : A) = (a : A) := by
  cases e
  rfl

/-- The actual conjugated lift's prime transports to the common normal stage
as the action of its conjugating element. -/
theorem DworkFiniteLift.conjugatedChosenPrime_commonStage
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W : OpenSubgroup G)
    (hWH : W ≤ H)
    (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) :
    let U := OrbitFunctor.conjugate G s.1 (F.fixedField hd_cont hd_surj)
    let T := (F.conjugate s).fixedField hd_cont hd_surj
    let hTU : T = U := F.conjugate_fixedField s hd_cont hd_surj
    let hWU : W ≤ U := by
      intro x hx
      have h := hnormal (s⁻¹) (H.inv_mem s.2) x hx
      exact hWS (by simpa only [inv_inv] using h)
    let hWT : W ≤ T := by rw [hTU]; exact hWU
    let πc : Fixed (A := A) T :=
      cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) hTU.symm)
        (actualFixedConjugate s.1 (F.fixedField hd_cont hd_surj)
          (F.chosenPrime hd_cont hd_surj v))
    actualFixedInclusion W T hWT πc =
      actualFixedAction H W hWH hnormal s
        (actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
          (F.chosenPrime hd_cont hd_surj v)) := by
  dsimp only
  have hTU := F.conjugate_fixedField s hd_cont hd_surj
  let U := OrbitFunctor.conjugate G s.1 (F.fixedField hd_cont hd_surj)
  have hWU : W ≤ U := by
    intro x hx
    have h := hnormal (s⁻¹) (H.inv_mem s.2) x hx
    exact hWS (by simpa only [inv_inv] using h)
  have hWT : W ≤ (F.conjugate s).fixedField hd_cont hd_surj := by
    rw [hTU]
    exact hWU
  have hbase := actualFixedInclusion_conjugate_eq_action
    H W (F.fixedField hd_cont hd_surj) hWH hWS hnormal s
    (F.chosenPrime hd_cont hd_surj v)
  apply Subtype.ext
  simp only [actualFixedInclusion_coe, actualFixedAction_coe]
  rw [actualFixed_cast_coe _ _ hTU.symm]
  rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The powered selected prime entering the conjugated lift's norm formula
has the same common-stage action description as the valuation-one prime. -/
theorem DworkFiniteLift.conjugatedTargetPrime_commonStage
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) :
    let S := F.fixedField hd_cont hd_surj
    let T := (F.conjugate s).fixedField hd_cont hd_surj
    let hTU : T = OrbitFunctor.conjugate G s.1 S :=
      F.conjugate_fixedField s hd_cont hd_surj
    let hWU : W ≤ OrbitFunctor.conjugate G s.1 S := by
      intro x hx
      have h := hnormal (s⁻¹) (H.inv_mem s.2) x hx
      exact hWS (by simpa only [inv_inv] using h)
    let hWT : W ≤ T := by rw [hTU]; exact hWU
    let πc : Fixed (A := A) T :=
      cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) hTU.symm)
        (actualFixedConjugate s.1 S (F.chosenPrime hd_cont hd_surj v))
    let k := (F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree S.toSubgroup
    actualFixedInclusion W T hWT (πc ^ k) =
      actualFixedAction H W hWH hnormal s
        (actualFixedInclusion W S hWS (F.chosenPrime hd_cont hd_surj v ^ k)) := by
  dsimp only
  rw [map_pow, map_pow, map_pow]
  exact congrArg (fun x : Fixed (A := A) W =>
    x ^ ((F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup))
    (F.conjugatedChosenPrime_commonStage s hd_cont hd_surj v W hWH hWS hnormal)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301LiftFixesCommonPrime.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A group element of a fixed field fixes its prime after inclusion into a
normal common finite stage. -/
theorem actualFixedAction_included_of_mem
    (H W S : OpenSubgroup G) (hWH : W ≤ H) (hWS : W ≤ S)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (hg : g.1 ∈ S) (a : Fixed (A := A) S) :
    actualFixedAction H W hWH hnormal g
      (actualFixedInclusion W S hWS a) =
      actualFixedInclusion W S hWS a := by
  apply Subtype.ext
  change (g : G) • (a : A) = (a : A)
  exact a.2 ⟨g.1, hg⟩

/-- The selected prime at a Dwork lift's Frobenius fixed field is fixed by
that lift at every normal common stage. -/
theorem DworkFiniteLift.lift_fixes_chosenPrime_commonStage
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) :
    actualFixedAction H W hWH hnormal F.lift
      (actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
        (F.chosenPrime hd_cont hd_surj v)) =
      actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
        (F.chosenPrime hd_cont hd_surj v) :=
  actualFixedAction_included_of_mem H W (F.fixedField hd_cont hd_surj)
    hWH hWS hnormal F.lift (F.lift_mem_fixedField hd_cont hd_surj)
    (F.chosenPrime hd_cont hd_surj v)

/-- The same fixedness holds for the powered prime used in Dwork's norm. -/
theorem DworkFiniteLift.lift_fixes_targetPrime_commonStage
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) :
    actualFixedAction H W hWH hnormal F.lift
      (actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
        (F.targetPrime hd_cont hd_surj v)) =
      actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
        (F.targetPrime hd_cont hd_surj v) :=
  actualFixedAction_included_of_mem H W (F.fixedField hd_cont hd_surj)
    hWH hWS hnormal F.lift (F.lift_mem_fixedField hd_cont hd_surj)
    (F.targetPrime hd_cont hd_surj v)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CommonStageNormProduct.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The actual coset norm, viewed in a normal common finite stage, is the
product of the actions on the included source element. -/
theorem actual_openNorm_commonStage_product
    (H W S : OpenSubgroup G) (hSH : S ≤ H) (hWH : W ≤ H) (hWS : W ≤ S)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (a : Fixed (A := A) S) :
    letI : Finite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
        (S.isOpen.preimage continuous_subtype_val)
    letI := Fintype.ofFinite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup)
    actualFixedInclusion W H hWH (openNorm S H hSH a) =
      ∏ q : H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup,
        actualFixedAction H W hWH hnormal (Quotient.out q)
          (actualFixedInclusion W S hWS a) := by
  classical
  letI : Finite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup S.toSubgroup hSH a = _
  unfold normValue
  change _ = (Fixed (A := A) W).subtype (∏ q,
    actualFixedAction H W hWH hnormal (Quotient.out q)
      (actualFixedInclusion W S hWS a))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro q hq
  change cosetAction G A H.toSubgroup S.toSubgroup hSH a q =
    (Quotient.out q : H).1 • (a : A)
  conv_lhs => rw [← Quotient.out_eq' q]
  exact cosetAction_mk G A H.toSubgroup S.toSubgroup hSH a (Quotient.out q)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusOrbitRepresentatives.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField
open scoped Pointwise

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- An open common stage absorbs the inertia in the Frobenius field, so
its cosets have representatives given by powers of the actual lift. -/
theorem DworkFiniteLift.commonStage_power_representative
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (x : G) (hx : x ∈ F.fixedField hd_cont hd_surj) :
    ∃ n : ℤ, ∃ w : G, w ∈ W ∧ F.lift.1 ^ n * w = x := by
  let K : Subgroup G := Subgroup.zpowers F.lift.1 ⊔ W.toSubgroup
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_mono (le_sup_right : W.toSubgroup ≤ K) W.isOpen
  have hKclosed : IsClosed (K : Set G) := K.isClosed_of_isOpen hKopen
  have hbase : Subgroup.zpowers F.lift.1 ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ K :=
    sup_le_sup le_rfl hIW
  have hfield : (F.fixedField hd_cont hd_surj).toSubgroup ≤ K :=
    Subgroup.topologicalClosure_minimal _ hbase hKclosed
  have hsN : F.lift.1 ∈ Subgroup.normalizer W.toSubgroup := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    constructor
    · exact hnormal F.lift.1 F.lift.2 y
    · intro hy
      have h := hnormal F.lift.1⁻¹ (H.inv_mem F.lift.2)
        (F.lift.1 * y * F.lift.1⁻¹) hy
      simpa [mul_assoc] using h
  have hzpN : Subgroup.zpowers F.lift.1 ≤ Subgroup.normalizer W.toSubgroup :=
    Subgroup.zpowers_le.mpr hsN
  have hxK : x ∈ K := hfield hx
  change x ∈ (K : Set G) at hxK
  rw [show (K : Set G) =
      (Subgroup.zpowers F.lift.1 : Set G) * (W.toSubgroup : Set G) from
        Subgroup.coe_mul_of_left_le_normalizer_right _ _ hzpN] at hxK
  obtain ⟨z, hz, w, hw, hzw⟩ := hxK
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, w, hw, ?_⟩
  change F.lift.1 ^ n = z at hn
  exact (congrArg (fun t : G => t * w) hn).trans hzw

/-- The actual Frobenius fixed-field quotient over a normal common stage
is generated by the image of the selected lift. -/
theorem DworkFiniteLift.commonStage_quotient_generated
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    [hWN : (W.toSubgroup.subgroupOf
      (F.fixedField hd_cont hd_surj).toSubgroup).Normal] :
    Subgroup.zpowers
      (QuotientGroup.mk (⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩ :
        F.fixedField hd_cont hd_surj) :
        (F.fixedField hd_cont hd_surj).toSubgroup ⧸
          W.toSubgroup.subgroupOf (F.fixedField hd_cont hd_surj).toSubgroup) = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  induction z using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨n, w, hw, hn⟩ :=
      F.commonStage_power_representative hd_cont hd_surj W hIW hnormal x.1 x.2
    let s : F.fixedField hd_cont hd_surj :=
      ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩
    have he : (QuotientGroup.mk (s ^ n) :
        (F.fixedField hd_cont hd_surj).toSubgroup ⧸
          W.toSubgroup.subgroupOf (F.fixedField hd_cont hd_surj).toSubgroup) =
        QuotientGroup.mk x := by
      apply QuotientGroup.eq.mpr
      change (F.lift.1 ^ n)⁻¹ * x.1 ∈ W
      rw [← hn]
      simpa only [inv_mul_cancel_left] using hw
    rw [← he]
    change (QuotientGroup.mk' _ (s ^ n)) ∈ _
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) n


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualCyclicOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- A genuine cyclic quotient makes the actual coset norm an orbit product. -/
theorem actual_openNorm_cyclicOrbit_product
    (S W : OpenSubgroup G) (hWS : W ≤ S)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (g : S) (a : Fixed (A := A) W)
    (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = ⊤) :
    ((openNorm W S hWS a : Fixed (A := A) S) : A) =
      ∏ i ∈ Finset.range (orderOf (QuotientGroup.mk g :
        S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup)),
        g.1 ^ i • (a : A) := by
  classical
  letI : Finite (S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' S.toSubgroup _ S.isOpen
      (W.isOpen.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup)
  let q : S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup := QuotientGroup.mk g
  have hq : IsOfFinOrder q := isOfFinOrder_of_finite q
  let e : Fin (orderOf q) ≃
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup :=
    (finEquivZPowers hq).trans (Equiv.subtypeUnivEquiv (fun x => by
      change x ∈ Subgroup.zpowers q
      rw [hgen]
      trivial))
  change normValue G A S.toSubgroup W.toSubgroup hWS a = _
  unfold normValue
  calc
    (∏ z, cosetAction G A S.toSubgroup W.toSubgroup hWS a z) =
        ∏ i : Fin (orderOf q),
          cosetAction G A S.toSubgroup W.toSubgroup hWS a (e i) :=
      (e.prod_comp _).symm
    _ = ∏ i : Fin (orderOf q), g.1 ^ (i : ℕ) • (a : A) := by
      apply Fintype.prod_congr
      intro i
      have hei : e i = QuotientGroup.mk (g ^ (i : ℕ)) := by
        change (QuotientGroup.mk' (W.toSubgroup.subgroupOf S.toSubgroup) g) ^ (i : ℕ) = QuotientGroup.mk' (W.toSubgroup.subgroupOf S.toSubgroup) (g ^ (i : ℕ))
        rw [map_pow]
      rw [hei, cosetAction_mk]
      rfl
    _ = _ := Fin.prod_univ_eq_prod_range (fun i : ℕ => g.1 ^ i • (a : A)) (orderOf q)

/-- Iteration of the actual finite-stage action agrees with powers of the
original group element. -/
theorem actualFixedAction_iterate_coe
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (n : ℕ) (a : Fixed (A := A) W) :
    (((actualFixedAction H W hWH hnormal g : Fixed (A := A) W →
      Fixed (A := A) W)^[n] a : Fixed (A := A) W) : A) = g.1 ^ n • (a : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change g.1 • _ = _
    rw [ih, pow_succ', mul_smul]

/-- The cyclic coset norm is the previously verified orbit product, at the
same normal finite stage. -/
theorem actual_openNorm_cyclicOrbit_powerProduct
    (S W : OpenSubgroup G) (hWS : W ≤ S)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (hnormal : ∀ g ∈ S, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : S) (a : Fixed (A := A) W)
    (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = ⊤) :
    actualFixedInclusion W S hWS (openNorm W S hWS a) =
      actualPowerProduct (actualFixedAction S W hWS hnormal g)
        (orderOf (QuotientGroup.mk g :
          S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup)) a := by
  apply Subtype.ext
  rw [actualFixedInclusion_coe, actual_openNorm_cyclicOrbit_product S W hWS g a hgen]
  unfold actualPowerProduct
  change _ = (Fixed (A := A) W).subtype (∏ i ∈ Finset.range _, _)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact (actualFixedAction_iterate_coe S W hWS hnormal g i a).symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualFrobeniusOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- At a normal common stage containing lower inertia, the actual norm to
this selected Frobenius fixed field is exactly the lift's orbit product. -/
theorem DworkFiniteLift.commonStage_orbitNorm
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (W : OpenSubgroup G) (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (a : Fixed (A := A) W) :
    actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS
      (openNorm W (F.fixedField hd_cont hd_surj) hWS a) =
    actualPowerProduct
      (actualFixedAction H W (hWS.trans (F.fixedField_le hd_cont hd_surj))
        hnormal F.lift)
      (W.toSubgroup.subgroupOf (F.fixedField hd_cont hd_surj).toSubgroup).index a := by
  let S := F.fixedField hd_cont hd_surj
  let s : S := ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩
  have hSWnormal : ∀ g ∈ S, ∀ x ∈ W, g * x * g⁻¹ ∈ W := by
    intro g hg x hx
    exact hnormal g (F.fixedField_le hd_cont hd_surj hg) x hx
  letI : (W.toSubgroup.subgroupOf S.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hWS).mpr (fun x g hx hg => hSWnormal g hg x hx)
  have hgen : Subgroup.zpowers (QuotientGroup.mk s :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = ⊤ :=
    F.commonStage_quotient_generated hd_cont hd_surj W hIW hnormal
  letI : Finite (S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' S.toSubgroup _ S.isOpen
      (W.isOpen.preimage continuous_subtype_val)
  have horder : orderOf (QuotientGroup.mk s :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) =
      (W.toSubgroup.subgroupOf S.toSubgroup).index := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen]
    exact (Subgroup.index_eq_card _).symm
  have h := actual_openNorm_cyclicOrbit_powerProduct S W hWS hSWnormal s a hgen
  rw [horder] at h
  exact h


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualLiftHilbert90.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Unit Hilbert 90 holds for the actual generator of a cyclic unramified
quotient, even when it is not the standardized arithmetic Frobenius. -/
theorem actual_cyclicGenerator_unitHilbert90
    (D : DegreeData G (ZP P))
    (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (S W : OpenSubgroup G) (hWS : W ≤ S)
    (hnormal : ∀ g ∈ S, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hIW : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ W.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (g : S)
    (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (w : Fixed (A := A) W) (hw : v.normalizedHom hd_surj W w = 1)
    (hwnorm : openNorm W S hWS w = 1) :
    ∃ b : Fixed (A := A) W, v.normalizedHom hd_surj W b = 1 ∧
      w = actualFixedAction S W hWS hnormal g b * b⁻¹ := by
  classical
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius S
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom S : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  obtain ⟨a, ha, hwa⟩ := (hc S W hWS hnormal hIW st hst').2 w hw hwnorm
  letI : Finite (S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' S.toSubgroup _ S.isOpen
      (W.isOpen.preimage continuous_subtype_val)
  let q : S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup := QuotientGroup.mk g
  have hq : IsOfFinOrder q := isOfFinOrder_of_finite q
  have hstq : (QuotientGroup.mk st :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) ∈ Submonoid.powers q := by
    change (QuotientGroup.mk st :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) ∈
        (Submonoid.powers q : Set _)
    rw [hq.powers_eq_zpowers]
    change _ ∈ Subgroup.zpowers q
    rw [hgen]
    trivial
  obtain ⟨n, hn⟩ := hstq
  have he : (QuotientGroup.mk (g ^ n) :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = QuotientGroup.mk st := by
    change QuotientGroup.mk' (W.toSubgroup.subgroupOf S.toSubgroup) (g ^ n) = _
    rw [map_pow]
    exact hn
  have hmem : (g.1 ^ n)⁻¹ * st.1 ∈ W := by
    have hh : (g ^ n)⁻¹ * st ∈ W.toSubgroup.subgroupOf S.toSubgroup :=
      QuotientGroup.eq.mp he
    exact hh
  have haction : st.1 • (a : A) = g.1 ^ n • (a : A) := by
    have hfix := a.2 ⟨(g.1 ^ n)⁻¹ * st.1, hmem⟩
    have hh := congrArg (fun z : A => g.1 ^ n • z) hfix
    simpa only [← mul_smul, mul_inv_cancel_left] using hh
  let b := actualPowerProduct (actualFixedAction S W hWS hnormal g) n a
  refine ⟨b, ?_, ?_⟩
  · rw [actual_normalizedHom_powerProduct hd_surj v S W hWS hnormal g n a]
    change v.normalizedHom hd_surj W a = 1 at ha
    rw [ha, one_pow]
  · apply Subtype.ext
    change (w : A) = ((actualFixedAction S W hWS hnormal g b * b⁻¹ :
      Fixed (A := A) W) : A)
    rw [show actualFixedAction S W hWS hnormal g b * b⁻¹ =
        (actualFixedAction S W hWS hnormal g : Fixed (A := A) W →
          Fixed (A := A) W)^[n] a * a⁻¹ from
      actualPowerProduct_coboundary _ n a]
    change (w : A) = _ * (a : A)⁻¹
    rw [actualFixedAction_iterate_coe, ← haction]
    exact hwa

/-- A common-stage prime can be corrected by a unit to be fixed by the
actual cyclic generator. This produces the prime used in Dwork's norm. -/
theorem actual_cyclicGenerator_correct_prime
    (D : DegreeData G (ZP P))
    (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (S W : OpenSubgroup G) (hWS : W ≤ S)
    (hnormal : ∀ g ∈ S, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hIW : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ W.toSubgroup)
    [hN : (W.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (g : S)
    (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ W.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (p : Fixed (A := A) W) :
    ∃ b : Fixed (A := A) W, v.normalizedHom hd_surj W b = 1 ∧
      actualFixedAction S W hWS hnormal g (p * b⁻¹) = p * b⁻¹ ∧
      v.normalizedHom hd_surj W (p * b⁻¹) = v.normalizedHom hd_surj W p := by
  let T : Fixed (A := A) W →* Fixed (A := A) W :=
    actualFixedAction S W hWS hnormal g
  let w := T p * p⁻¹
  have hw : v.normalizedHom hd_surj W w = 1 := by
    dsimp only [w, T]
    rw [map_mul, map_inv, actual_normalizedHom_fixedAction]
    exact mul_inv_cancel _
  have hwnorm : openNorm W S hWS w = 1 := by
    dsimp only [w, T]
    rw [map_mul, map_inv, actual_openNorm_fixedAction S W hWS hnormal g p]
    exact mul_inv_cancel _
  obtain ⟨b, hb, he⟩ := actual_cyclicGenerator_unitHilbert90 D hd_surj v hc
    S W hWS hnormal hIW g hgen w hw hwnorm
  refine ⟨b, hb, ?_, ?_⟩
  · change T (p * b⁻¹) = p * b⁻¹
    change T p * p⁻¹ = T b * b⁻¹ at he
    have hep : T p = T b * b⁻¹ * p := (mul_inv_eq_iff_eq_mul).mp he
    rw [map_mul, map_inv, hep]
    calc
      T b * b⁻¹ * p * (T b)⁻¹ = (T b * (T b)⁻¹) * (p * b⁻¹) := by ac_rfl
      _ = p * b⁻¹ := by rw [mul_inv_cancel, one_mul]
  · rw [map_mul, map_inv, hb, inv_one, mul_one]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CorrectedPrimeDescent.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A common-stage element fixed by the lift descends to its actual closed
Frobenius fixed field. The open stage makes the stabilizer closed. -/
theorem DworkFiniteLift.commonStage_fixed_descends
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (a : Fixed (A := A) W) (ha : F.lift.1 • (a : A) = (a : A)) :
    ∃ b : Fixed (A := A) (F.fixedField hd_cont hd_surj), (b : A) = (a : A) := by
  let K := MulAction.stabilizer G (a : A)
  have hWK : W.toSubgroup ≤ K := by
    intro x hx
    exact a.2 ⟨x, hx⟩
  have hKopen : IsOpen (K : Set G) := Subgroup.isOpen_mono hWK W.isOpen
  have hKclosed : IsClosed (K : Set G) := K.isClosed_of_isOpen hKopen
  have hbase : Subgroup.zpowers F.lift.1 ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ K := by
    apply sup_le
    · exact Subgroup.zpowers_le.mpr ha
    · exact hIW.trans hWK
  have hfield : (F.fixedField hd_cont hd_surj).toSubgroup ≤ K :=
    Subgroup.topologicalClosure_minimal _ hbase hKclosed
  refine ⟨⟨a.1, ?_⟩, rfl⟩
  intro x
  exact hfield x.2

/-- One common-stage normalized prime admits an actual unit correction
whose quotient is a normalized prime in the chosen Frobenius fixed field. -/
theorem DworkFiniteLift.commonStage_corrected_prime
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (W : OpenSubgroup G) (hWS : W ≤ F.fixedField hd_cont hd_surj)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hISW : (F.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (p : Fixed (A := A) W) (hp : v.normalizedHom hd_surj W p =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ b : Fixed (A := A) W, v.normalizedHom hd_surj W b = 1 ∧
      ∃ π : Fixed (A := A) (F.fixedField hd_cont hd_surj),
        actualFixedInclusion W (F.fixedField hd_cont hd_surj) hWS π = p * b⁻¹ ∧
        v.normalizedHom hd_surj (F.fixedField hd_cont hd_surj) π =
          Multiplicative.ofAdd (1 : ZP P) := by
  let S := F.fixedField hd_cont hd_surj
  let s : S := ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩
  have hSWnormal : ∀ g ∈ S, ∀ x ∈ W, g * x * g⁻¹ ∈ W := by
    intro g hg x hx
    exact hnormal g (F.fixedField_le hd_cont hd_surj hg) x hx
  letI : (W.toSubgroup.subgroupOf S.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hWS).mpr (fun x g hx hg => hSWnormal g hg x hx)
  have hgen := F.commonStage_quotient_generated hd_cont hd_surj W hIW hnormal
  obtain ⟨b, hb, hfixed, hval⟩ := actual_cyclicGenerator_correct_prime D hd_surj v hc
    S W hWS hSWnormal hISW s hgen p
  have hfixed' : F.lift.1 • ((p * b⁻¹ : Fixed (A := A) W) : A) =
      ((p * b⁻¹ : Fixed (A := A) W) : A) := congrArg Subtype.val hfixed
  obtain ⟨π, hπ⟩ := F.commonStage_fixed_descends hd_cont hd_surj W hIW (p * b⁻¹) hfixed'
  have he : actualFixedInclusion W S hWS π = p * b⁻¹ := Subtype.ext hπ
  refine ⟨b, hb, π, he, ?_⟩
  rw [← actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W S hWS hISW π,
    he, hval, hp]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CorrectedPrimeNormIdentity.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- An actual unit correction at the common stage expresses its prime norm
as the selected-field prime norm raised to the relative index. -/
theorem actual_correctedPrime_norm_identity
    (H S W : OpenSubgroup G) (hSH : S ≤ H) (hWS : W ≤ S)
    (p b : Fixed (A := A) W) (π : Fixed (A := A) S)
    (hπ : actualFixedInclusion W S hWS π = p * b⁻¹) :
    openNorm W H (hWS.trans hSH) p =
      (openNorm S H hSH π) ^
        (W.toSubgroup.subgroupOf S.toSubgroup).index *
      openNorm W H (hWS.trans hSH) b := by
  have hp : p = actualFixedInclusion W S hWS π * b := by
    rw [hπ, mul_assoc, inv_mul_cancel, mul_one]
  rw [hp, map_mul]
  have ht : openNorm W H (hWS.trans hSH)
      (actualFixedInclusion W S hWS π) =
      (openNorm S H hSH π) ^
        (W.toSubgroup.subgroupOf S.toSubgroup).index := by
    rw [← actual_openNorm_trans_apply W S H hWS hSH]
    have hf : openNorm W S hWS (actualFixedInclusion W S hWS π) =
        π ^ (W.toSubgroup.subgroupOf S.toSubgroup).index :=
      actual_openNorm_fixed_power S W hWS π
    rw [hf, map_pow]
  rw [ht]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalTowerNormEquivariance.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

private def normalStageConj (H S : OpenSubgroup G) (hSH : S ≤ H)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S) (g : H) : S ≃* S where
  toFun x := ⟨g.1 * x.1 * g.1⁻¹, hSN g.1 g.2 x.1 x.2⟩
  invFun x := ⟨g.1⁻¹ * x.1 * g.1, by
    simpa using hSN g.1⁻¹ (H.inv_mem g.2) x.1 x.2⟩
  left_inv x := by apply Subtype.ext; dsimp; group
  right_inv x := by apply Subtype.ext; dsimp; group
  map_mul' x y := by apply Subtype.ext; dsimp; group

private def normalStageConjCosets
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T) (g : H) :
    (S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) ≃
      (S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) :=
  Quotient.congr (normalStageConj H S hSH hSN g).toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change x.1⁻¹ * y.1 ∈ T ↔
      (g.1 * x.1 * g.1⁻¹)⁻¹ * (g.1 * y.1 * g.1⁻¹) ∈ T
    constructor
    · intro h
      have hh := hTN g.1 g.2 (x.1⁻¹ * y.1) h
      convert hh using 1 <;> group
    · intro h
      have hh := hTN g.1⁻¹ (H.inv_mem g.2)
        ((g.1 * x.1 * g.1⁻¹)⁻¹ * (g.1 * y.1 * g.1⁻¹)) h
      convert hh using 1 <;> group)

/-- Actual norms in a normal finite tower commute with all upper actions. -/
theorem actual_openNorm_normalTower_equivariant
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : H) (a : Fixed (A := A) T) :
    openNorm T S hTS
      (actualFixedAction H T (hTS.trans hSH) hTN g a) =
    actualFixedAction H S hSH hSN g (openNorm T S hTS a) := by
  classical
  letI : Finite (S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' S.toSubgroup _ S.isOpen
      (T.isOpen.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup)
  let e := normalStageConjCosets H S T hSH hTS hSN hTN g
  have ht (q : S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) :
      cosetAction G A S.toSubgroup T.toSubgroup hTS
        (actualFixedAction H T (hTS.trans hSH) hTN g a) (e q) =
      g.1 • cosetAction G A S.toSubgroup T.toSubgroup hTS a q := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (g.1 * x.1 * g.1⁻¹) • (g.1 • (a : A)) = g.1 • (x.1 • (a : A))
      simp only [← mul_smul, inv_mul_cancel_right]
  apply Subtype.ext
  change normValue G A S.toSubgroup T.toSubgroup hTS _ =
    g.1 • normValue G A S.toSubgroup T.toSubgroup hTS a
  unfold normValue
  rw [Finset.smul_prod']
  calc
    (∏ q, cosetAction G A S.toSubgroup T.toSubgroup hTS
      (actualFixedAction H T (hTS.trans hSH) hTN g a) q) =
        ∏ q, cosetAction G A S.toSubgroup T.toSubgroup hTS
          (actualFixedAction H T (hTS.trans hSH) hTN g a) (e q) :=
      (e.prod_comp _).symm
    _ = _ := by
      apply Fintype.prod_congr
      intro q
      exact ht q


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCyclicCorrectionLift.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The finite unit-cohomology lift and norm-one correction used by universal
norm descent, with every norm and action taken on the actual finite tower. -/
theorem actual_finiteCyclicCorrection_lift
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (hIT : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ T.toSubgroup)
    [hN : (T.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (g : S) (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (φ : H) (τ : Fin 3 → H)
    (u : Fixed (A := A) S) (c : Fin 3 → Fixed (A := A) S)
    (hu : v.normalizedHom hd_surj S u = 1)
    (hcunit : ∀ i, v.normalizedHom hd_surj S (c i) = 1)
    (hstar : actualFixedAction H S hSH hSN φ u * u⁻¹ =
      ∏ i, actualFixedAction H S hSH hSN (τ i) (c i) * (c i)⁻¹) :
    ∃ (uBar : Fixed (A := A) T) (cBar : Fin 3 → Fixed (A := A) T)
      (y : Fixed (A := A) T),
      v.normalizedHom hd_surj T uBar = 1 ∧
      (∀ i, v.normalizedHom hd_surj T (cBar i) = 1) ∧
      v.normalizedHom hd_surj T y = 1 ∧
      openNorm T S hTS uBar = u ∧
      (∀ i, openNorm T S hTS (cBar i) = c i) ∧
      actualFixedAction S T hTS
        (fun z hz x hx => hTN z (hSH hz) x hx) g y * y⁻¹ =
      (actualFixedAction H T (hTS.trans hSH) hTN φ uBar * uBar⁻¹) *
        (∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (cBar i) *
          (cBar i)⁻¹)⁻¹ := by
  classical
  have hTN' : ∀ z ∈ S, ∀ x ∈ T, z * x * z⁻¹ ∈ T :=
    fun z hz x hx => hTN z (hSH hz) x hx
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius S
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd (residueDegree D.degree.toMonoidHom S : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  have hsurj := (hc S T hTS hTN' hIT st hst').1
  obtain ⟨uBar, huBar, hnorm⟩ := hsurj u hu
  have hlift (i : Fin 3) := hsurj (c i) (hcunit i)
  choose cBar hcBar hcnorm using hlift
  let δ : Fixed (A := A) T :=
    (actualFixedAction H T (hTS.trans hSH) hTN φ uBar * uBar⁻¹) *
      (∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (cBar i) *
        (cBar i)⁻¹)⁻¹
  have hδunit : v.normalizedHom hd_surj T δ = 1 := by
    dsimp only [δ]
    simp only [map_mul, map_inv, map_prod, actual_normalizedHom_fixedAction]
    simp only [mul_inv_cancel, Finset.prod_const_one, inv_one, mul_one]
  have hδnorm : openNorm T S hTS δ = 1 := by
    dsimp only [δ]
    simp only [map_mul, map_inv, map_prod,
      actual_openNorm_normalTower_equivariant H S T hSH hTS hSN hTN,
      hnorm, hcnorm]
    rw [hstar, mul_inv_cancel]
  obtain ⟨y, hy, he⟩ := actual_cyclicGenerator_unitHilbert90 D hd_surj v hc
    S T hTS hTN' hIT g hgen δ hδunit hδnorm
  exact ⟨uBar, cBar, y, huBar, hcBar, hy, hnorm, hcnorm, he.symm⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCorrectedEquation.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {B : Type*} [CommGroup B]

/-- Algebraic corrected equation after lifting the three upper correction
units into the actual finite cyclic stage. -/
theorem actual_finiteCorrectedEquation
    (φ g : B →* B) (τ : Fin 3 → B →* B)
    (n : ℕ) (u y : B) (c : Fin 3 → B)
    (hpower : g y = (φ : B → B)^[n] y)
    (hdelta : g y * y⁻¹ =
      (φ u * u⁻¹) * (∏ i, τ i (c i) * (c i)⁻¹)⁻¹) :
    let w := u * (actualPowerProduct φ n y)⁻¹
    φ w * w⁻¹ = ∏ i, τ i (c i) * (c i)⁻¹ := by
  dsimp only
  let b := actualPowerProduct φ n y
  let C := ∏ i, τ i (c i) * (c i)⁻¹
  have hcob : φ b * b⁻¹ = g y * y⁻¹ := by
    rw [actualPowerProduct_coboundary, hpower]
  have hdelta' : C * (g y * y⁻¹) = φ u * u⁻¹ := by
    rw [hdelta]
    dsimp only [C]
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  calc
    φ (u * b⁻¹) * (u * b⁻¹)⁻¹ =
        (φ u * u⁻¹) * (φ b * b⁻¹)⁻¹ := by
      rw [map_mul, map_inv]
      simp only [mul_inv_rev, inv_inv]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = C := by
      rw [hcob]
      apply mul_right_cancel (b := g y * y⁻¹)
      calc
        ((φ u * u⁻¹) * (g y * y⁻¹)⁻¹) * (g y * y⁻¹) =
            φ u * u⁻¹ := by group
        _ = C * (g y * y⁻¹) := hdelta'.symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCorrectedEquationSpecialization.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The actual finite-stage corrected equation after the HC correction
lift, under the power-tower relation g=φ^n on the lower field. -/
theorem actual_finiteCorrectedEquation_fixedStage
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (g : S) (n : ℕ) (τ : Fin 3 → H)
    (u y : Fixed (A := A) T) (c : Fin 3 → Fixed (A := A) T)
    (hpower : ∀ a : Fixed (A := A) T,
      actualFixedAction S T hTS
        (fun z hz x hx => hTN z (hSH hz) x hx) g a =
      (actualFixedAction H T (hTS.trans hSH) hTN φ :
        Fixed (A := A) T → Fixed (A := A) T)^[n] a)
    (hdelta : actualFixedAction S T hTS
        (fun z hz x hx => hTN z (hSH hz) x hx) g y * y⁻¹ =
      (actualFixedAction H T (hTS.trans hSH) hTN φ u * u⁻¹) *
        (∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (c i) *
          (c i)⁻¹)⁻¹) :
    let w := u *
      (actualPowerProduct
        (actualFixedAction H T (hTS.trans hSH) hTN φ) n y)⁻¹
    actualFixedAction H T (hTS.trans hSH) hTN φ w * w⁻¹ =
      ∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (c i) *
        (c i)⁻¹ := by
  let φT : Fixed (A := A) T →* Fixed (A := A) T :=
    actualFixedAction H T (hTS.trans hSH) hTN φ
  let gT : Fixed (A := A) T →* Fixed (A := A) T :=
    actualFixedAction S T hTS
    (fun z hz x hx => hTN z (hSH hz) x hx) g
  let τT : Fin 3 → Fixed (A := A) T →* Fixed (A := A) T :=
    fun i => actualFixedAction H T (hTS.trans hSH) hTN (τ i)
  exact actual_finiteCorrectedEquation φT gT τT n u y c (hpower y) hdelta


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCorrectedEquationBundle.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Bundles the actual unit-cohomology lift with the corrected Frobenius
equation on a chosen power tower. -/
theorem actual_finiteCyclicCorrection_correctedEquation
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (hIT : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ T.toSubgroup)
    [hN : (T.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (g : S) (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (φ : H) (n : ℕ)
    (hpower : ∀ a : Fixed (A := A) T,
      actualFixedAction S T hTS
        (fun z hz x hx => hTN z (hSH hz) x hx) g a =
      (actualFixedAction H T (hTS.trans hSH) hTN φ :
        Fixed (A := A) T → Fixed (A := A) T)^[n] a)
    (τ : Fin 3 → H)
    (u : Fixed (A := A) S) (c : Fin 3 → Fixed (A := A) S)
    (hu : v.normalizedHom hd_surj S u = 1)
    (hcunit : ∀ i, v.normalizedHom hd_surj S (c i) = 1)
    (hstar : actualFixedAction H S hSH hSN φ u * u⁻¹ =
      ∏ i, actualFixedAction H S hSH hSN (τ i) (c i) * (c i)⁻¹) :
    ∃ (uBar : Fixed (A := A) T) (cBar : Fin 3 → Fixed (A := A) T)
      (w : Fixed (A := A) T),
      v.normalizedHom hd_surj T uBar = 1 ∧
      (∀ i, v.normalizedHom hd_surj T (cBar i) = 1) ∧
      v.normalizedHom hd_surj T w = 1 ∧
      openNorm T S hTS uBar = u ∧
      (∀ i, openNorm T S hTS (cBar i) = c i) ∧
      actualFixedAction H T (hTS.trans hSH) hTN φ w * w⁻¹ =
        ∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (cBar i) *
          (cBar i)⁻¹ := by
  obtain ⟨uBar, cBar, y, huBar, hcBar, hy, hnorm, hcnorm, hdelta⟩ :=
    actual_finiteCyclicCorrection_lift D hd_surj v hc H S T hSH hTS hSN hTN
      hIT g hgen φ τ u c hu hcunit hstar
  let φT : Fixed (A := A) T →* Fixed (A := A) T :=
    actualFixedAction H T (hTS.trans hSH) hTN φ
  let w := uBar * (actualPowerProduct φT n y)⁻¹
  have hw : v.normalizedHom hd_surj T w = 1 := by
    dsimp only [w]
    rw [map_mul, map_inv]
    have hpowerUnit := actual_normalizedHom_powerProduct hd_surj v H T
      (hTS.trans hSH) hTN φ n y
    rw [hpowerUnit, huBar, hy]
    simp
  have he := actual_finiteCorrectedEquation_fixedStage H S T hSH hTS hTN
    φ g n τ uBar y cBar hpower hdelta
  exact ⟨uBar, cBar, w, huBar, hcBar, hw, hnorm, hcnorm, he⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalTowerFrobeniusPower.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The geometric relation needed by the finite corrected equation follows
from equality of actual group elements modulo the lower open subgroup. -/
theorem actual_normalTower_powerAction_of_coset_eq
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (g : S) (n : ℕ)
    (hpow : (φ.1 ^ n)⁻¹ * g.1 ∈ T) :
    ∀ a : Fixed (A := A) T,
      actualFixedAction S T hTS
        (fun z hz x hx => hTN z (hSH hz) x hx) g a =
      (actualFixedAction H T (hTS.trans hSH) hTN φ :
        Fixed (A := A) T → Fixed (A := A) T)^[n] a := by
  intro a
  apply Subtype.ext
  rw [actualFixedAction_coe, actualFixedAction_iterate_coe]
  change g.1 • (a : A) = φ.1 ^ n • (a : A)
  have hfixed := a.2 ⟨(φ.1 ^ n)⁻¹ * g.1, hpow⟩
  have hh := congrArg (fun z : A => φ.1 ^ n • z) hfixed
  simpa only [← mul_smul, mul_inv_cancel_left] using hh


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteCorrectedEquationNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Taking a normal-stage norm of a corrected action equation preserves
its three correction terms exactly. -/
theorem actual_finiteCorrectedEquation_norm
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (τ : Fin 3 → H)
    (w : Fixed (A := A) T) (c : Fin 3 → Fixed (A := A) T)
    (heq : actualFixedAction H T (hTS.trans hSH) hTN φ w * w⁻¹ =
      ∏ i, actualFixedAction H T (hTS.trans hSH) hTN (τ i) (c i) *
        (c i)⁻¹) :
    actualFixedAction H S hSH hSN φ (openNorm T S hTS w) *
      (openNorm T S hTS w)⁻¹ =
      ∏ i, actualFixedAction H S hSH hSN (τ i) (openNorm T S hTS (c i)) *
        (openNorm T S hTS (c i))⁻¹ := by
  have h := congrArg (openNorm T S hTS) heq
  simp only [map_mul, map_inv, map_prod,
    actual_openNorm_normalTower_equivariant H S T hSH hTS hSN hTN] at h
  exact h


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CorrectedEquationUpperNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Upper norm kills each actual action coboundary in the corrected finite
equation. -/
theorem actual_finiteCorrectedEquation_upperNorm
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (τ : Fin 3 → H)
    (w : Fixed (A := A) T) (c : Fin 3 → Fixed (A := A) T)
    (heq : actualFixedAction H T hTH hnormal φ w * w⁻¹ =
      ∏ i, actualFixedAction H T hTH hnormal (τ i) (c i) *
        (c i)⁻¹) :
    openNorm T H hTH
      (∏ i, actualFixedAction H T hTH hnormal (τ i) (c i) *
        (c i)⁻¹) = 1 := by
  rw [← heq, map_mul, map_inv, actual_openNorm_fixedAction]
  exact mul_inv_cancel _


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ThreeCorrectionActionIdentity.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The three actual unit corrections at a normal finite stage have an
exact action-coboundary product identity. -/
theorem actual_threeCorrection_actionIdentity
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (τ₁ τ₄ : H) (p₁ p₃ p₄ : Fixed (A := A) W) :
    let T₁ := actualFixedAction H W hWH hnormal τ₁
    let T₄ := actualFixedAction H W hWH hnormal τ₄
    (T₄ p₄ * p₄⁻¹) * (T₁ p₁ * p₁⁻¹) *
      (p₃ * (T₄ (T₁ p₃))⁻¹) =
    (T₄ (p₄ * p₃⁻¹) * (p₄ * p₃⁻¹)⁻¹) *
      (T₁ (p₁ * p₃⁻¹) * (p₁ * p₃⁻¹)⁻¹) *
      (T₄ (p₃ * (T₁ p₃)⁻¹) * (p₃ * (T₁ p₃)⁻¹)⁻¹) := by
  dsimp only
  exact actualThreeCorrectionIdentity _ _ p₁ p₃ p₄


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualNormOrbitDoubleCoset.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The exact coset decomposition needed for a Frobenius norm identity:
when each H/S coset is represented by a Frobenius power times an inertia
coset, the actual coset-product norm is the corresponding orbit product. -/
theorem actual_normValue_frobeniusPower_inertiaProduct
    (H I J S : Subgroup G) (hIH : I ≤ H) (hJI : J ≤ I) (hJS : J ≤ S)
    (hSH : S ≤ H)
    [Fintype (H ⧸ S.subgroupOf H)] [Fintype (I ⧸ J.subgroupOf I)]
    (φ : H) (n : ℕ)
    (e : (I ⧸ J.subgroupOf I) × Fin n ≃ H ⧸ S.subgroupOf H)
    (p : fixedSubgroup G A S)
    (hterm : ∀ r : I ⧸ J.subgroupOf I, ∀ i : Fin n,
      cosetAction G A H S hSH p (e (r, i)) =
        φ.1 ^ (i : ℕ) •
          cosetAction G A I J hJI
            (⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩ : fixedSubgroup G A J) r) :
    normValue G A H S hSH p =
      ∏ i ∈ Finset.range n,
        φ.1 ^ i • normValue G A I J hJI
          (⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩ : fixedSubgroup G A J) := by
  classical
  let pJ : fixedSubgroup G A J :=
    ⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩
  unfold normValue
  letI : Fintype (H ⧸ S.subgroupOf H) := Fintype.ofFinite _
  letI : Fintype (I ⧸ J.subgroupOf I) := Fintype.ofFinite _
  calc
    (∏ q : H ⧸ S.subgroupOf H, cosetAction G A H S hSH p q) =
        ∏ t : (I ⧸ J.subgroupOf I) × Fin n,
          cosetAction G A H S hSH p (e t) := (e.prod_comp _).symm
    _ = ∏ i : Fin n, ∏ r : I ⧸ J.subgroupOf I,
          φ.1 ^ (i : ℕ) • cosetAction G A I J hJI pJ r := by
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      apply Fintype.prod_congr
      intro i
      apply Fintype.prod_congr
      intro r
      exact hterm r i
    _ = ∏ i : Fin n, φ.1 ^ (i : ℕ) •
          (∏ r : I ⧸ J.subgroupOf I, cosetAction G A I J hJI pJ r) := by
      apply Fintype.prod_congr
      intro i
      rw [Finset.smul_prod']
    _ = _ := by
      exact Fin.prod_univ_eq_prod_range
        (fun i : ℕ => φ.1 ^ i •
          (∏ r : I ⧸ J.subgroupOf I, cosetAction G A I J hJI pJ r)) n


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualNormOrbitDoubleCosetOpen.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Open-subgroup version of the Frobenius–inertia coset product identity,
for the actual openNorm of a selected fixed-field prime. -/
theorem actual_openNorm_frobeniusPower_inertiaProduct
    (H S : OpenSubgroup G) (hSH : S ≤ H)
    (I J : Subgroup G) (hIH : I ≤ H.toSubgroup) (hJI : J ≤ I)
    (hJS : J ≤ S.toSubgroup)
    [Fintype (I ⧸ J.subgroupOf I)]
    (φ : H) (n : ℕ)
    (e : (I ⧸ J.subgroupOf I) × Fin n ≃
      H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup)
    (p : Fixed (A := A) S)
    (hterm : ∀ r : I ⧸ J.subgroupOf I, ∀ i : Fin n,
      cosetAction G A H.toSubgroup S.toSubgroup hSH p (e (r, i)) =
        φ.1 ^ (i : ℕ) •
          cosetAction G A I J hJI
            (⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩ : fixedSubgroup G A J) r) :
    ((openNorm S H hSH p : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range n,
        φ.1 ^ i • normValue G A I J hJI
          (⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩ : fixedSubgroup G A J) := by
  letI : Finite (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  letI : Fintype (H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup) :=
    Fintype.ofFinite _
  exact actual_normValue_frobeniusPower_inertiaProduct
    H.toSubgroup I J S.toSubgroup hIH hJI hJS hSH φ n e p hterm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusCosetTerm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Pointwise action formula for a proposed Frobenius–inertia coset map.
This is the action half of the actual double-coset norm identity. -/
theorem actual_frobeniusInertia_cosetTerm
    (H S : OpenSubgroup G) (hSH : S ≤ H)
    (I J : Subgroup G) (hJI : J ≤ I) (hJS : J ≤ S.toSubgroup)
    (φ : H) (p : Fixed (A := A) S)
    (r : I ⧸ J.subgroupOf I) (i : ℕ)
    (k : H.toSubgroup)
    (hk : k.1 = φ.1 ^ i * (Quotient.out r : I).1) :
    cosetAction G A H.toSubgroup S.toSubgroup hSH p (QuotientGroup.mk k) =
      φ.1 ^ i •
        cosetAction G A I J hJI
          (⟨p.1, fun j => p.2 ⟨j.1, hJS j.2⟩⟩ : fixedSubgroup G A J) r := by
  conv_rhs => rw [← Quotient.out_eq' r]
  rw [cosetAction_mk, cosetAction_mk]
  change k.1 • (p : A) = φ.1 ^ i • ((Quotient.out r : I).1 • (p : A))
  rw [hk, mul_smul]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusCosetMap.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G]

/-- Concrete Frobenius-power and inertia-coset map. -/
noncomputable def actualFrobeniusInertiaCosetMap
    (H S I J : Subgroup G) (hIH : I ≤ H)
    (φ : H) (n : ℕ) :
    (I ⧸ J.subgroupOf I) × Fin n → H ⧸ S.subgroupOf H :=
  fun t =>
    let kI : I := Quotient.out t.1
    QuotientGroup.mk (⟨φ.1 ^ t.2.1 * kI.1,
      H.mul_mem (H.pow_mem φ.2 _) (hIH kI.2)⟩ : H)

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G]

/-- Injectivity of the concrete Frobenius–inertia coset map reduces to
separation of distinct powers modulo the selected fixed field. -/
theorem actualFrobeniusInertiaCosetMap_injective
    (H S I J : Subgroup G) (hIH : I ≤ H)
    (hJI : J ≤ I) (hJS : J ≤ S)
    (hJ : ∀ x : G, x ∈ I → x ∈ S → x ∈ J)
    (φ : H) (n : ℕ)
    (hdegree : ∀ (r t : I ⧸ J.subgroupOf I) (i j : Fin n),
      (φ.1 ^ (i : ℕ) * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ (j : ℕ) * (Quotient.out t : I).1) ∈ S → i = j) :
    Function.Injective
      (actualFrobeniusInertiaCosetMap H S I J hIH φ n) := by
  intro ⟨r, i⟩ ⟨t, j⟩ he
  have hcoset :
      ((φ.1 ^ i.1 * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ j.1 * (Quotient.out t : I).1)) ∈ S := by
    change QuotientGroup.mk (⟨φ.1 ^ i.1 * (Quotient.out r : I).1, _⟩ : H) =
      QuotientGroup.mk (⟨φ.1 ^ j.1 * (Quotient.out t : I).1, _⟩ : H) at he
    have hh := QuotientGroup.eq.mp he
    exact hh
  have hij : i = j := hdegree r t i j hcoset
  subst j
  have hrt : r = t := by
    rw [← Quotient.out_eq' r, ← Quotient.out_eq' t]
    apply QuotientGroup.eq.mpr
    have hh : ((Quotient.out r : I).1⁻¹ * (Quotient.out t : I).1) ∈ S := by
      convert hcoset using 1 <;> group
    have hI : ((Quotient.out r : I).1⁻¹ * (Quotient.out t : I).1) ∈ I :=
      I.mul_mem (I.inv_mem (Quotient.out r).2) (Quotient.out t).2
    have hJmem : ((Quotient.out r : I).1⁻¹ * (Quotient.out t : I).1) ∈ J := by
      exact hJ _ hI hh
    exact hJmem
  simp [hrt]

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G]

/-- The concrete Frobenius–inertia map is surjective when every H element
has a representative φ^i times an inertia element modulo S. -/
theorem actualFrobeniusInertiaCosetMap_surjective
    (H S I J : Subgroup G) (hIH : I ≤ H) (hJS : J ≤ S)
    (φ : H) (n : ℕ)
    (hrepresent : ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S) :
    Function.Surjective
      (actualFrobeniusInertiaCosetMap H S I J hIH φ n) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨i, k, hk⟩ := hrepresent x
    let r : I ⧸ J.subgroupOf I := QuotientGroup.mk k
    refine ⟨(r, i), ?_⟩
    change QuotientGroup.mk (⟨φ.1 ^ i.1 * (Quotient.out r : I).1, _⟩ : H) =
      QuotientGroup.mk x
    apply QuotientGroup.eq.mpr
    have hr : ((Quotient.out r : I).1⁻¹ * k.1) ∈ J := by
      have he : (QuotientGroup.mk (Quotient.out r : I) :
          I ⧸ J.subgroupOf I) = QuotientGroup.mk k := by
        exact Quotient.out_eq' r
      have hh := QuotientGroup.eq.mp he
      exact hh
    have hks : (φ.1 ^ i.1 * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ i.1 * k.1) ∈ S := by
      convert hJS hr using 1 <;> group
    have hprod := S.mul_mem hks hk
    change ((φ.1 ^ i.1 * (Quotient.out r : I).1)⁻¹ * x.1) ∈ S
    simpa only [mul_assoc, mul_inv_cancel_left] using hprod

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G]

/-- Exact coset equivalence, packaged from separation and coverage for the
actual Frobenius–inertia representatives. -/
noncomputable def actualFrobeniusInertiaCosetEquiv
    (H S I J : Subgroup G) (hIH : I ≤ H)
    (hJI : J ≤ I) (hJS : J ≤ S)
    (hJ : ∀ x : G, x ∈ I → x ∈ S → x ∈ J)
    (φ : H) (n : ℕ)
    (hdegree : ∀ (r t : I ⧸ J.subgroupOf I) (i j : Fin n),
      (φ.1 ^ (i : ℕ) * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ (j : ℕ) * (Quotient.out t : I).1) ∈ S → i = j)
    (hrepresent : ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S) :
    (I ⧸ J.subgroupOf I) × Fin n ≃ H ⧸ S.subgroupOf H :=
  Equiv.ofBijective (actualFrobeniusInertiaCosetMap H S I J hIH φ n)
    ⟨actualFrobeniusInertiaCosetMap_injective H S I J hIH hJI hJS hJ φ n hdegree,
      actualFrobeniusInertiaCosetMap_surjective H S I J hIH hJS φ n hrepresent⟩

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G Q : Type*} [Group G] [Group Q]

/-- Degree separation criterion for the Frobenius–inertia coset map. -/
theorem actualFrobeniusInertia_degree_separation
    (H S I J : Subgroup G) (hIH : I ≤ H)
    (d : G →* Q) (K : Subgroup Q)
    [K.Normal]
    (hIker : ∀ x : I, d x.1 = 1)
    (hSdegree : ∀ x : G, x ∈ S → d x ∈ K)
    (φ : H) (n : ℕ)
    (horder : orderOf (QuotientGroup.mk (d φ.1) : Q ⧸ K) = n) :
    ∀ (r t : I ⧸ J.subgroupOf I) (i j : Fin n),
      (φ.1 ^ (i : ℕ) * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ (j : ℕ) * (Quotient.out t : I).1) ∈ S → i = j := by
  intro r t i j hS
  let q : Q ⧸ K := QuotientGroup.mk (d φ.1)
  have heq : q ^ (i : ℕ) = q ^ (j : ℕ) := by
    have hmem : d ((φ.1 ^ i.1 * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ j.1 * (Quotient.out t : I).1)) ∈ K := hSdegree _ hS
    have hh : (QuotientGroup.mk (d ((φ.1 ^ i.1 * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ j.1 * (Quotient.out t : I).1))) : Q ⧸ K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv, map_pow, hIker, map_one,
      mul_one, one_mul] at hh
    exact (inv_mul_eq_one.mp hh)
  have hi : (i : ℕ) < orderOf q := horder.symm ▸ i.2
  have hj : (j : ℕ) < orderOf q := horder.symm ▸ j.2
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj heq)


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G Q : Type*} [Group G] [Group Q]

/-- Combines the verified finite-degree separation with the concrete
representative coverage to yield the coset equivalence. -/
noncomputable def actualFrobeniusInertiaCosetEquiv_of_degree
    (H S I J : Subgroup G) (hIH : I ≤ H)
    (hJI : J ≤ I) (hJS : J ≤ S)
    (hJ : ∀ x : G, x ∈ I → x ∈ S → x ∈ J)
    (d : G →* Q) (K : Subgroup Q) [K.Normal]
    (hIker : ∀ x : I, d x.1 = 1)
    (hSdegree : ∀ x : G, x ∈ S → d x ∈ K)
    (φ : H) (n : ℕ)
    (horder : orderOf (QuotientGroup.mk (d φ.1) : Q ⧸ K) = n)
    (hrepresent : ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S) :
    (I ⧸ J.subgroupOf I) × Fin n ≃ H ⧸ S.subgroupOf H :=
  actualFrobeniusInertiaCosetEquiv H S I J hIH hJI hJS hJ φ n
    (actualFrobeniusInertia_degree_separation H S I J hIH d K
      hIker hSdegree φ n horder) hrepresent

end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusCosetCoverage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G Q : Type*} [Group G] [Group Q]

/-- Degree matching supplies the needed Frobenius–inertia representative:
once `φ^i` matches the degree coset of `x`, a lift from S of the residual
degree leaves an element in the inertia kernel. -/
theorem actualFrobeniusInertia_representative_of_degree
    (H S I : Subgroup G) (hSH : S ≤ H) (hIH : I ≤ H)
    (d : G →* Q) (K : Subgroup Q)
    (hI : ∀ x : G, x ∈ H → d x = 1 → x ∈ I)
    (hSimage : ∀ y : Q, y ∈ K → ∃ s : G, s ∈ S ∧ d s = y)
    (φ : H) (n : ℕ)
    (hcover : ∀ x : H, ∃ i : Fin n,
      d ((φ.1 ^ (i : ℕ))⁻¹ * x.1) ∈ K) :
    ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨s, hs, hds⟩ := hSimage _ hi
  let k : G := (φ.1 ^ (i : ℕ))⁻¹ * x.1 * s⁻¹
  have hkH : k ∈ H := H.mul_mem
    (H.mul_mem (H.inv_mem (H.pow_mem φ.2 _)) x.2)
    (H.inv_mem (hSH hs))
  have hdk : d k = 1 := by
    dsimp only [k]
    rw [map_mul, map_inv, ← hds]
    exact mul_inv_cancel _
  have hkI : k ∈ I := hI k hkH hdk
  refine ⟨i, ⟨k, hkI⟩, ?_⟩
  change (φ.1 ^ (i : ℕ) * k)⁻¹ * x.1 ∈ S
  have he : φ.1 ^ (i : ℕ) * k = x.1 * s⁻¹ := by
    dsimp only [k]
    group
  rw [he]
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    using hs


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusDegreeCosetCoverage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G Q : Type*} [Group G] [Group Q]

/-- A finite degree quotient generated by the image of φ supplies exactly
the degree-coset coverage used by Frobenius–inertia representatives. -/
theorem actual_finiteDegreeCoset_coverage
    (H : Subgroup G) (d : G →* Q) (K : Subgroup Q)
    [K.Normal] [Finite (Q ⧸ K)]
    (φ : H) (n : ℕ)
    (hgen : Subgroup.zpowers (QuotientGroup.mk (d φ.1) : Q ⧸ K) = ⊤)
    (horder : orderOf (QuotientGroup.mk (d φ.1) : Q ⧸ K) = n) :
    ∀ x : H, ∃ i : Fin n,
      d ((φ.1 ^ (i : ℕ))⁻¹ * x.1) ∈ K := by
  intro x
  let q : Q ⧸ K := QuotientGroup.mk (d φ.1)
  have hmem : (QuotientGroup.mk (d x.1) : Q ⧸ K) ∈ Subgroup.zpowers q := by
    rw [hgen]
    trivial
  let e := finEquivZPowers (isOfFinOrder_of_finite q)
  obtain ⟨i, hi⟩ := e.surjective ⟨QuotientGroup.mk (d x.1), hmem⟩
  have heq : q ^ (i : ℕ) = QuotientGroup.mk (d x.1) :=
    congrArg Subtype.val hi
  refine ⟨⟨i.1, horder ▸ i.2⟩, ?_⟩
  have hdq : (QuotientGroup.mk
      (d ((φ.1 ^ (i : ℕ))⁻¹ * x.1)) : Q ⧸ K) = 1 := by
    simp only [map_mul, map_inv, map_pow]
    change (q ^ (i : ℕ))⁻¹ * QuotientGroup.mk (d x.1) = 1
    rw [← heq, inv_mul_cancel]
  exact (QuotientGroup.eq_one_iff _).mp hdq


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusCosetFullCoverage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G Q : Type*} [Group G] [Group Q]

/-- The finite degree quotient and the actual degree image of S provide
full representative coverage for the Frobenius–inertia coset map. -/
theorem actualFrobeniusInertia_representative_of_finiteDegree
    (H S I : Subgroup G) (hSH : S ≤ H) (hIH : I ≤ H)
    (d : G →* Q) (K : Subgroup Q)
    [K.Normal] [Finite (Q ⧸ K)]
    (hI : ∀ x : G, x ∈ H → d x = 1 → x ∈ I)
    (hSimage : ∀ y : Q, y ∈ K → ∃ s : G, s ∈ S ∧ d s = y)
    (φ : H) (n : ℕ)
    (hgen : Subgroup.zpowers (QuotientGroup.mk (d φ.1) : Q ⧸ K) = ⊤)
    (horder : orderOf (QuotientGroup.mk (d φ.1) : Q ⧸ K) = n) :
    ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S := by
  apply actualFrobeniusInertia_representative_of_degree H S I hSH hIH
    d K hI hSimage φ n
  exact actual_finiteDegreeCoset_coverage H d K φ n hgen horder


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalizedDegreeCosetEquiv.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Actual normalized-degree image on an open S≤H. -/
noncomputable def actualNormalizedDegreeImage
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H) :
    Subgroup (Multiplicative (ZP P)) :=
  (S.toSubgroup.subgroupOf H.toSubgroup).map
    (D.normalizedDegree H).toMonoidHom

/-- Finiteness of the actual normalized-degree quotient. -/
theorem actualNormalizedDegreeImage_finite
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H) :
    Finite ((Multiplicative (ZP P)) ⧸
      actualNormalizedDegreeImage D H S hSH) := by
  let J := S.toSubgroup.subgroupOf H.toSubgroup
  let dH := (D.normalizedDegree H).toMonoidHom
  have hfin : Finite (H.toSubgroup ⧸ J) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  have hindex : (J.map dH).index ∣ J.index :=
    J.index_map_dvd (D.normalizedDegree_surjective H)
  apply (J.map dH).index_ne_zero_iff_finite.mp
  exact ne_zero_of_dvd_ne_zero J.index_ne_zero_of_finite hindex

/-- The degree-one arithmetic Frobenius generates the finite quotient and
has order exactly its index. -/
theorem actualNormalizedDegreeImage_frobenius_order
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    orderOf (QuotientGroup.mk (D.normalizedDegree H φ) :
      (Multiplicative (ZP P)) ⧸ actualNormalizedDegreeImage D H S hSH) =
      (actualNormalizedDegreeImage D H S hSH).index := by
  let K := actualNormalizedDegreeImage D H S hSH
  letI : K.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S hSH
  rw [hφ]
  exact zp_finiteQuotient_diagonal_order P K


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalizedDegreeCosetCoverage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Lift any element of the actual S normalized-degree image to S. -/
theorem actualNormalizedDegreeImage_lift
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (y : Multiplicative (ZP P))
    (hy : y ∈ actualNormalizedDegreeImage D H S hSH) :
    ∃ s : G, ∃ hs : s ∈ S,
      D.normalizedDegree H ⟨s, hSH hs⟩ = y := by
  obtain ⟨s, hs, he⟩ := hy
  exact ⟨s.1, hs, he⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The actual normalized-degree kernel on H is the inertia subgroup H∩ker d. -/
theorem actualNormalizedDegree_inertia
    (D : DegreeData G (ZP P)) (H : OpenSubgroup G)
    (x : H) (hx : D.normalizedDegree H x = 1) :
    x.1 ∈ H.toSubgroup ⊓ D.degree.toMonoidHom.ker := by
  refine ⟨x.2, ?_⟩
  have hker := D.normalizedDegree_ker H
  have hm : x ∈ D.inertia.subgroupOf H.toSubgroup := by
    rw [← hker]
    exact hx
  exact hm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalizedDegreeFullCoverage.lean. -/
section

set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Actual Frobenius–inertia representatives for any open S≤H, using the
normalized H degree and a degree-one arithmetic Frobenius. -/
theorem actualNormalizedDegree_fullCosetCoverage
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
    let n := (actualNormalizedDegreeImage D H S hSH).index
    ∀ x : H, ∃ i : Fin n, ∃ k : I,
      (φ.1 ^ (i : ℕ) * k.1)⁻¹ * x.1 ∈ S := by
  dsimp only
  let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  let K := actualNormalizedDegreeImage D H S hSH
  let n := K.index
  letI : K.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S hSH
  have horder := actualNormalizedDegreeImage_frobenius_order D H S hSH φ hφ
  have hgen : Subgroup.zpowers
      (QuotientGroup.mk (D.normalizedDegree H φ) :
        (Multiplicative (ZP P)) ⧸ K) = ⊤ := by
    rw [hφ]
    exact zp_finiteQuotient_diagonal_generates P K
  intro x
  let q : Multiplicative (ZP P) ⧸ K :=
    QuotientGroup.mk (D.normalizedDegree H φ)
  have hmem : (QuotientGroup.mk (D.normalizedDegree H x) :
      Multiplicative (ZP P) ⧸ K) ∈ Subgroup.zpowers q := by
    rw [hgen]
    trivial
  let e := finEquivZPowers (isOfFinOrder_of_finite q)
  obtain ⟨j, hj⟩ := e.surjective
    ⟨QuotientGroup.mk (D.normalizedDegree H x), hmem⟩
  have heq : q ^ (j : ℕ) = QuotientGroup.mk (D.normalizedDegree H x) :=
    congrArg Subtype.val hj
  have hjn : j.1 < n := by
    have hqn : orderOf q = n := horder
    exact hqn ▸ j.2
  let i : Fin n := ⟨j.1, hjn⟩
  have hi : D.normalizedDegree H ((φ ^ (i : ℕ))⁻¹ * x) ∈ K := by
    have he : (QuotientGroup.mk
        (D.normalizedDegree H ((φ ^ (i : ℕ))⁻¹ * x)) :
        Multiplicative (ZP P) ⧸ K) = 1 := by
      rw [map_mul, map_inv, map_pow]
      change (q ^ (j : ℕ))⁻¹ * QuotientGroup.mk (D.normalizedDegree H x) = 1
      rw [← heq, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp he
  obtain ⟨s, hs, hds⟩ :=
    actualNormalizedDegreeImage_lift D H S hSH _ hi
  let k : G := (φ.1 ^ i.1)⁻¹ * x.1 * s⁻¹
  have hkH : k ∈ H := H.mul_mem
    (H.mul_mem (H.inv_mem (H.pow_mem φ.2 _)) x.2)
    (H.inv_mem (hSH hs))
  have hdk : D.normalizedDegree H ⟨k, hkH⟩ = 1 := by
    dsimp only [k]
    have he : (⟨k, hkH⟩ : H) =
        ⟨(φ.1 ^ i.1)⁻¹ * x.1, H.mul_mem
          (H.inv_mem (H.pow_mem φ.2 _)) x.2⟩ *
        ⟨s⁻¹, H.inv_mem (hSH hs)⟩ := rfl
    rw [he, map_mul]
    have hsinv : D.normalizedDegree H
        (⟨s⁻¹, H.inv_mem (hSH hs)⟩ : H) =
        (D.normalizedDegree H ⟨s, hSH hs⟩)⁻¹ := by
      exact map_inv (D.normalizedDegree H) (⟨s, hSH hs⟩ : H)
    rw [hsinv]
    change D.normalizedDegree H ((φ ^ (i : ℕ))⁻¹ * x) *
      (D.normalizedDegree H ⟨s, hSH hs⟩)⁻¹ = 1
    rw [hds]
    exact mul_inv_cancel _
  have hkI : k ∈ I :=
    actualNormalizedDegree_inertia D H ⟨k, hkH⟩ hdk
  refine ⟨i, ⟨k, hkI⟩, ?_⟩
  change (φ.1 ^ i.1 * k)⁻¹ * x.1 ∈ S
  have he : φ.1 ^ i.1 * k = x.1 * s⁻¹ := by
    dsimp only [k]
    group
  rw [he]
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hs


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalizedDegreeCosetEquivalence.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The normalized degree separates distinct Frobenius powers modulo S. -/
theorem actualNormalizedDegree_cosetSeparation
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
    let J := I ⊓ S.toSubgroup
    let n := (actualNormalizedDegreeImage D H S hSH).index
    ∀ (r t : I ⧸ J.subgroupOf I) (i j : Fin n),
      (φ.1 ^ (i : ℕ) * (Quotient.out r : I).1)⁻¹ *
        (φ.1 ^ (j : ℕ) * (Quotient.out t : I).1) ∈ S → i = j := by
  dsimp only
  let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  let J := I ⊓ S.toSubgroup
  let K := actualNormalizedDegreeImage D H S hSH
  let n := K.index
  letI : K.Normal := inferInstance
  intro r t i j hS
  let a : H := ⟨φ.1 ^ i.1 * (Quotient.out r : I).1,
    H.mul_mem (H.pow_mem φ.2 _) (Quotient.out r).2.1⟩
  let b : H := ⟨φ.1 ^ j.1 * (Quotient.out t : I).1,
    H.mul_mem (H.pow_mem φ.2 _) (Quotient.out t).2.1⟩
  have hmem : D.normalizedDegree H (a⁻¹ * b) ∈ K := by
    have hsab : (a⁻¹ * b).1 ∈ S := hS
    exact ⟨a⁻¹ * b, hsab, rfl⟩
  have hquot : (QuotientGroup.mk (D.normalizedDegree H (a⁻¹ * b)) :
      Multiplicative (ZP P) ⧸ K) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  have hr : D.normalizedDegree H
      ⟨(Quotient.out r : I).1, (Quotient.out r).2.1⟩ = 1 := by
    have hm : (⟨(Quotient.out r : I).1,
        (Quotient.out r).2.1⟩ : H) ∈ D.inertia.subgroupOf H.toSubgroup :=
      (Quotient.out r).2.2
    rw [← D.normalizedDegree_ker H] at hm
    exact hm
  have ht : D.normalizedDegree H
      ⟨(Quotient.out t : I).1, (Quotient.out t).2.1⟩ = 1 := by
    have hm : (⟨(Quotient.out t : I).1,
        (Quotient.out t).2.1⟩ : H) ∈ D.inertia.subgroupOf H.toSubgroup :=
      (Quotient.out t).2.2
    rw [← D.normalizedDegree_ker H] at hm
    exact hm
  let q : Multiplicative (ZP P) ⧸ K := QuotientGroup.mk (D.normalizedDegree H φ)
  have heq : q ^ (i : ℕ) = q ^ (j : ℕ) := by
    change (QuotientGroup.mk
      (D.normalizedDegree H (a⁻¹ * b)) : Multiplicative (ZP P) ⧸ K) = 1 at hquot
    change (QuotientGroup.mk
      (D.normalizedDegree H ((φ ^ i.1 *
        ⟨(Quotient.out r : I).1, (Quotient.out r).2.1⟩)⁻¹ *
        (φ ^ j.1 *
        ⟨(Quotient.out t : I).1, (Quotient.out t).2.1⟩))) :
        Multiplicative (ZP P) ⧸ K) = 1 at hquot
    simp only [map_mul, map_inv, map_pow, hr, ht, map_one,
      mul_one] at hquot
    exact inv_mul_eq_one.mp hquot
  have horder : orderOf q = n :=
    actualNormalizedDegreeImage_frobenius_order D H S hSH φ hφ
  have hi : (i : ℕ) < orderOf q := horder.symm ▸ i.2
  have hj : (j : ℕ) < orderOf q := horder.symm ▸ j.2
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj heq)


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Explicit Frobenius–inertia representatives of every H/S coset. -/
noncomputable def actualNormalizedDegree_cosetEquiv
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
    let J := I ⊓ S.toSubgroup
    let n := (actualNormalizedDegreeImage D H S hSH).index
    (I ⧸ J.subgroupOf I) × Fin n ≃
      H.toSubgroup ⧸ S.toSubgroup.subgroupOf H.toSubgroup := by
  dsimp only
  let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  let J := I ⊓ S.toSubgroup
  let n := (actualNormalizedDegreeImage D H S hSH).index
  have hIH : I ≤ H.toSubgroup := fun _ hx => hx.1
  have hJI : J ≤ I := fun _ hx => hx.1
  have hJS : J ≤ S.toSubgroup := fun _ hx => hx.2
  have hJ : ∀ x : G, x ∈ I → x ∈ S.toSubgroup → x ∈ J :=
    fun _ hI hS => ⟨hI, hS⟩
  exact actualFrobeniusInertiaCosetEquiv H.toSubgroup S.toSubgroup I J
    hIH hJI hJS hJ φ n
    (actualNormalizedDegree_cosetSeparation D H S hSH φ hφ)
    (actualNormalizedDegree_fullCosetCoverage D H S hSH φ hφ)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormalizedDegreeNormProduct.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The relative inertia coset space is finite. -/
theorem actualNormalizedDegree_inertiaCosets_finite
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
    let J := I ⊓ S.toSubgroup
    Finite (I ⧸ J.subgroupOf I) := by
  dsimp only
  let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  let J := I ⊓ S.toSubgroup
  let K := actualNormalizedDegreeImage D H S hSH
  let n := K.index
  let e := actualNormalizedDegree_cosetEquiv D H S hSH φ hφ
  letI : Finite (H.toSubgroup ⧸
      S.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (S.isOpen.preimage continuous_subtype_val)
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S hSH
  have hn : 0 < n := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  letI : Finite ((I ⧸ J.subgroupOf I) × Fin n) :=
    Finite.of_equiv _ e.symm
  exact Finite.of_injective (fun r => (r, (⟨0, hn⟩ : Fin n)))
    (fun _ _ h => (Prod.mk.inj h).1)

/-- Actual open norm as a Frobenius orbit of the relative inertia norm. -/
theorem actualNormalizedDegree_openNorm_orbit
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) S)
    [Finite (((H.toSubgroup ⊓ D.degree.toMonoidHom.ker) : Subgroup G) ⧸
      (((H.toSubgroup ⊓ D.degree.toMonoidHom.ker) : Subgroup G) ⊓ S.toSubgroup).subgroupOf
        ((H.toSubgroup ⊓ D.degree.toMonoidHom.ker) : Subgroup G))] :
    let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
    let J := I ⊓ S.toSubgroup
    let n := (actualNormalizedDegreeImage D H S hSH).index
    ((openNorm S H hSH p : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range n,
        φ.1 ^ i • normValue G A I J (fun _ hx => hx.1)
          (⟨p.1, fun j => p.2 ⟨j.1, j.2.2⟩⟩ : fixedSubgroup G A J) := by
  dsimp only
  let I := H.toSubgroup ⊓ D.degree.toMonoidHom.ker
  let J := I ⊓ S.toSubgroup
  let n := (actualNormalizedDegreeImage D H S hSH).index
  have hIH : I ≤ H.toSubgroup := fun _ hx => hx.1
  have hJI : J ≤ I := fun _ hx => hx.1
  have hJS : J ≤ S.toSubgroup := fun _ hx => hx.2
  let e := actualNormalizedDegree_cosetEquiv D H S hSH φ hφ
  letI : Fintype (I ⧸ J.subgroupOf I) := Fintype.ofFinite _
  apply actual_openNorm_frobeniusPower_inertiaProduct
    H S hSH I J hIH hJI hJS φ n e p
  intro r i
  exact actual_frobeniusInertia_cosetTerm H S hSH I J hJI hJS φ p r i
    ⟨φ.1 ^ i.1 * (Quotient.out r : I).1,
      H.mul_mem (H.pow_mem φ.2 _) (hIH (Quotient.out r).2)⟩ rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldInertiaIntersection.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The selected field meets upper inertia in precisely lower inertia. -/
theorem DworkFiniteLift.upperInertia_inter_fixedField
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index) :
    (H.toSubgroup ⊓ D.degree.toMonoidHom.ker) ⊓
      (F.fixedField hd_cont hd_surj).toSubgroup =
    L.toSubgroup ⊓ D.degree.toMonoidHom.ker := by
  ext x
  constructor
  · rintro ⟨⟨_, hxker⟩, hxS⟩
    have hxL := F.fixedField_inertia_le_lower hd_cont hd_surj hsupport
      ⟨hxS, hxker⟩
    exact ⟨hxL, hxker⟩
  · rintro ⟨hxL, hxker⟩
    exact ⟨⟨hLH hxL, hxker⟩,
      F.lower_inertia_le_fixedField hd_cont hd_surj ⟨hxL, hxker⟩⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The inertia factor of the actual selected-field norm is the genuine
unramified norm from L to H. -/
theorem DworkFiniteLift.selectedPrime_inertiaNorm
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (p : Fixed (A := A) (F.fixedField hd_cont hd_surj))
    [Finite (unramifiedSubgroup D.degree.toMonoidHom H ⧸
      (unramifiedSubgroup D.degree.toMonoidHom L).subgroupOf
        (unramifiedSubgroup D.degree.toMonoidHom H))] :
    let I := unramifiedSubgroup D.degree.toMonoidHom H
    let J := unramifiedSubgroup D.degree.toMonoidHom L
    normValue G A I J (unramifiedSubgroup_mono D.degree.toMonoidHom hLH)
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A J) =
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨p.1, fun j => p.2
          ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
          fixedSubgroup G A J) : fixedSubgroup G A I) : A) := by
  dsimp only
  rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldNormIdentity.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Changing a subgroup by equality does not change its coset norm. -/
theorem actual_normValue_change_lower
    (I J K : Subgroup G) (hJ : J ≤ I) (hK : K ≤ I)
    [Finite (I ⧸ J.subgroupOf I)] [Finite (I ⧸ K.subgroupOf I)]
    (hJK : J = K)
    (aJ : fixedSubgroup G A J) (aK : fixedSubgroup G A K)
    (ha : aJ.1 = aK.1) :
    normValue G A I J hJ aJ = normValue G A I K hK aK := by
  subst K
  have he : aJ = aK := Subtype.ext ha
  subst aK
  rfl

/-- Concrete Frobenius orbit norm identity for a chosen selected-field prime. -/
theorem DworkFiniteLift.selectedField_norm_orbit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) (F.fixedField hd_cont hd_surj)) :
    let S := F.fixedField hd_cont hd_surj
    let n := (actualNormalizedDegreeImage D H S
      (F.fixedField_le hd_cont hd_surj)).index
    ((openNorm S H (F.fixedField_le hd_cont hd_surj) p :
      Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range n,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨p.1, fun j => p.2
              ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  dsimp only
  let S := F.fixedField hd_cont hd_surj
  let I := unramifiedSubgroup D.degree.toMonoidHom H
  let J := I ⊓ S.toSubgroup
  let K := unramifiedSubgroup D.degree.toMonoidHom L
  have hJ : J = K := F.upperInertia_inter_fixedField
    hd_cont hd_surj hsupport
  letI : Finite (I ⧸ K.subgroupOf I) :=
    unramified_quotient_finite D.degree.toMonoidHom L H
  letI : Finite (I ⧸ J.subgroupOf I) := by
    rw [hJ]
    infer_instance
  have hfinite :
      Finite (((H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G) ⧸
        ((H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G) ⊓
          S.toSubgroup).subgroupOf
          (H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G))) := by
    change Finite (I ⧸ J.subgroupOf I)
    infer_instance
  letI := hfinite
  have hnorm := actualNormalizedDegree_openNorm_orbit
    D H S (F.fixedField_le hd_cont hd_surj) φ hφ p
  dsimp only at hnorm
  change ((openNorm S H (F.fixedField_le hd_cont hd_surj) p :
      Fixed (A := A) H) : A) =
    ∏ i ∈ Finset.range (actualNormalizedDegreeImage D H S
      (F.fixedField_le hd_cont hd_surj)).index,
      φ.1 ^ i • normValue G A I J (fun _ hx => hx.1)
        (⟨p.1, fun j => p.2 ⟨j.1, j.2.2⟩⟩ :
          fixedSubgroup G A J) at hnorm
  have hfactor : normValue G A I J (fun _ hx => hx.1)
        (⟨p.1, fun j => p.2 ⟨j.1, j.2.2⟩⟩ :
          fixedSubgroup G A J) =
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨p.1, fun j => p.2
          ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
          fixedSubgroup G A K) : fixedSubgroup G A I) : A) := by
    exact actual_normValue_change_lower I J K (fun _ hx => hx.1)
      (unramifiedSubgroup_mono D.degree.toMonoidHom hLH)
      hJ _ _ rfl
  simpa only [hfactor] using hnorm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldOrbitLength.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The finite Frobenius orbit length divides the selected lift exponent. -/
theorem DworkFiniteLift.selectedField_orbitLength_dvd_exponent
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    (actualNormalizedDegreeImage D H
      (F.fixedField hd_cont hd_surj)
      (F.fixedField_le hd_cont hd_surj)).index ∣ F.exponent := by
  let S := F.fixedField hd_cont hd_surj
  let K := actualNormalizedDegreeImage D H S
    (F.fixedField_le hd_cont hd_surj)
  letI : K.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S
      (F.fixedField_le hd_cont hd_surj)
  have hmem : D.normalizedDegree H F.lift ∈ K := by
    refine ⟨F.lift, F.lift_mem_fixedField hd_cont hd_surj, ?_⟩
    rfl
  have hpow : (QuotientGroup.mk (D.normalizedDegree H φ) :
      Multiplicative (ZP P) ⧸ K) ^ F.exponent = 1 := by
    have he : (Multiplicative.ofAdd (1 : ZP P)) ^ F.exponent =
        D.normalizedDegree H F.lift := by
      rw [F.normalized_degree]
      exact (zp_positive_eq_pow_one P F.exponent).symm
    calc
      (QuotientGroup.mk (D.normalizedDegree H φ) :
          Multiplicative (ZP P) ⧸ K) ^ F.exponent =
          QuotientGroup.mk ((Multiplicative.ofAdd (1 : ZP P)) ^
            F.exponent) := by rw [hφ]; exact (map_pow
              (QuotientGroup.mk' K) (Multiplicative.ofAdd (1 : ZP P))
              F.exponent).symm
      _ = QuotientGroup.mk (D.normalizedDegree H F.lift) := by rw [he]
      _ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
  rw [← actualNormalizedDegreeImage_frobenius_order
    D H S (F.fixedField_le hd_cont hd_surj) φ hφ]
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PeriodicOrbitProduct.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

variable {B : Type*} [CommGroup B]

/-- A full-period orbit product is invariant under its acting map. -/
theorem actualPowerProduct_fixed_of_period
    (F : B →* B) (n : ℕ) (x : B)
    (hperiod : (F : B → B)^[n] x = x) :
    F (actualPowerProduct F n x) = actualPowerProduct F n x := by
  have h := actualPowerProduct_coboundary F n x
  rw [hperiod, mul_inv_cancel] at h
  exact mul_inv_eq_one.mp h

end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PeriodicOrbitRepetition.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

variable {B : Type*} [CommGroup B]

/-- Repeating a Frobenius orbit raises its norm by the repetition count. -/
theorem actualPowerProduct_mul_period
    (F : B →* B) (n k : ℕ) (x : B)
    (hperiod : (F : B → B)^[n] x = x) :
    actualPowerProduct F (n * k) x =
      (actualPowerProduct F n x) ^ k := by
  have hperiod_mul (m : ℕ) : (F : B → B)^[n * m] x = x := by
    induction m with
    | zero => simp
    | succ m hm =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hperiod, hm]
  induction k with
  | zero => simp
  | succ k ih =>
      have hshift (i : ℕ) :
          (F : B → B)^[n * k + i] x = (F : B → B)^[i] x := by
        rw [add_comm, Function.iterate_add_apply, hperiod_mul]
      rw [Nat.mul_succ, actualPowerProduct, Finset.prod_range_add]
      simp_rw [hshift]
      change actualPowerProduct F (n * k) x * actualPowerProduct F n x =
        actualPowerProduct F n x ^ (k + 1)
      rw [ih, pow_succ]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PoweredSelectedFieldNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The powered-prime exponent is precisely the orbit repetition count once
the selected-field residue index is identified. -/
theorem actual_targetPrime_exponent_eq_repetition
    (e n r s : ℕ) (hn : n ∣ e) (hs : s = n * r) (hpos : 0 < s) :
    (e * r) / s = e / n := by
  obtain ⟨k, rfl⟩ := hn
  subst s
  have hnpos : n ≠ 0 := by
    intro hnzero
    simp [hnzero] at hpos
  calc
    (n * k * r) / (n * r) = (n * r * k) / (n * r) := by
      congr 1
      ac_rfl
    _ = k := Nat.mul_div_cancel_left k hpos
    _ = (n * k) / n := by simp [hnpos]

/-- The norm of the powered target prime is the powered norm of the selected
prime. The exponent remains an integer quotient for arbitrary prime sets. -/
theorem DworkFiniteLift.targetPrime_openNorm_pow
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) =
      (openNorm (F.fixedField hd_cont hd_surj) H
        (F.fixedField_le hd_cont hd_surj)
        (F.chosenPrime hd_cont hd_surj v)) ^
        ((F.exponent * D.residueDegree H.toSubgroup) /
          D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup) := by
  exact map_pow
    (openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj))
    (F.chosenPrime hd_cont hd_surj v)
    ((F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldResidueOrbitIndex.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The finite normalized-degree orbit index is the relative residue index. -/
theorem actualNormalizedDegreeImage_index_mul_residueDegree
    (D : DegreeData G (ZP P)) (H S : OpenSubgroup G) (hSH : S ≤ H) :
    (actualNormalizedDegreeImage D H S hSH).index *
      D.residueDegree H.toSubgroup = D.residueDegree S.toSubgroup := by
  let J : Subgroup H.toSubgroup := S.toSubgroup.subgroupOf H.toSubgroup
  let f : H.toSubgroup →* Multiplicative (ZP P) :=
    D.degree.toMonoidHom.comp H.toSubgroup.subtype
  let g : H.toSubgroup →* Multiplicative (ZP P) :=
    (D.normalizedDegree H).toMonoidHom
  have hker : f.ker = g.ker := by
    ext x
    change x ∈ D.inertia.subgroupOf H.toSubgroup ↔
      x ∈ (D.normalizedDegree H).toMonoidHom.ker
    rw [D.normalizedDegree_ker H]
  have hrawS : J.map f = D.subgroupImage S.toSubgroup := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.1, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hSH hs⟩, hs, rfl⟩
  have hrawH : f.range = D.subgroupImage H.toSubgroup := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have hnorm : J.map g = actualNormalizedDegreeImage D H S hSH := rfl
  have hsurj : Function.Surjective g := D.normalizedDegree_surjective H
  have hindexg := J.index_map g
  rw [hnorm, g.range_eq_top_of_surjective hsurj, Subgroup.index_top,
    mul_one] at hindexg
  have hindexf := J.index_map f
  rw [hrawS, hrawH] at hindexf
  change D.residueDegree S.toSubgroup =
    (J ⊔ f.ker).index * D.residueDegree H.toSubgroup at hindexf
  rw [hker] at hindexf
  rw [hindexg]
  exact hindexf.symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldPrimeRepetition.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The selected target prime contributes exactly one norm per actual
Frobenius orbit, repeated as many times as the lift exponent requires. -/
theorem DworkFiniteLift.targetPrime_openNorm_repetition
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let n := (actualNormalizedDegreeImage D H
      (F.fixedField hd_cont hd_surj)
      (F.fixedField_le hd_cont hd_surj)).index
    openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) =
      (openNorm (F.fixedField hd_cont hd_surj) H
        (F.fixedField_le hd_cont hd_surj)
        (F.chosenPrime hd_cont hd_surj v)) ^ (F.exponent / n) := by
  dsimp only
  let S := F.fixedField hd_cont hd_surj
  let n := (actualNormalizedDegreeImage D H S
    (F.fixedField_le hd_cont hd_surj)).index
  have hindex : n * D.residueDegree H.toSubgroup =
      D.residueDegree S.toSubgroup :=
    actualNormalizedDegreeImage_index_mul_residueDegree D H S
      (F.fixedField_le hd_cont hd_surj)
  have hdvd : n ∣ F.exponent :=
    F.selectedField_orbitLength_dvd_exponent hd_cont hd_surj φ hφ
  have hexp :
      (F.exponent * D.residueDegree H.toSubgroup) /
        D.residueDegree S.toSubgroup = F.exponent / n :=
    actual_targetPrime_exponent_eq_repetition _ _ _ _ hdvd
      hindex.symm (Nat.pos_of_ne_zero (D.residueDegree_open_ne_zero S))
  rw [F.targetPrime_openNorm_pow hd_cont hd_surj v, hexp]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PoweredSelectedFieldOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Actual selected-field target norm, with Frobenius orbit length and
repetition count kept distinct for arbitrary selected prime sets. -/
theorem DworkFiniteLift.targetPrime_norm_orbit_repetition
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let S := F.fixedField hd_cont hd_surj
    let n := (actualNormalizedDegreeImage D H S
      (F.fixedField_le hd_cont hd_surj)).index
    ((openNorm S H (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) =
      (∏ i ∈ Finset.range n,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨(F.chosenPrime hd_cont hd_surj v).1, fun j =>
              (F.chosenPrime hd_cont hd_surj v).2
                ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A)) ^
        (F.exponent / n) := by
  dsimp only
  have hnorm := F.selectedField_norm_orbit hd_cont hd_surj hsupport
    φ hφ (F.chosenPrime hd_cont hd_surj v)
  have hpow := F.targetPrime_openNorm_repetition hd_cont hd_surj v φ hφ
  rw [hpow]
  change ((openNorm (F.fixedField hd_cont hd_surj) H
    (F.fixedField_le hd_cont hd_surj)
    (F.chosenPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) ^ _ = _
  rw [hnorm]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301InertiaNormNormalizer.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- A conjugation-stable finite coset product is fixed by an element that
fixes its input. -/
theorem actual_normValue_fixed_of_normalizer
    (I J : Subgroup G) (hJI : J ≤ I)
    [Finite (I ⧸ J.subgroupOf I)]
    (s : G)
    (hI : ∀ x ∈ I, s * x * s⁻¹ ∈ I)
    (hIinv : ∀ x ∈ I, s⁻¹ * x * s ∈ I)
    (hJ : ∀ x ∈ J, s * x * s⁻¹ ∈ J)
    (hJinv : ∀ x ∈ J, s⁻¹ * x * s ∈ J)
    (a : fixedSubgroup G A J) (ha : s • (a : A) = (a : A)) :
    s • normValue G A I J hJI a = normValue G A I J hJI a := by
  classical
  let eI : I ≃* I := {
    toFun := fun x => ⟨s * x.1 * s⁻¹, hI x.1 x.2⟩
    invFun := fun x => ⟨s⁻¹ * x.1 * s, hIinv x.1 x.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      dsimp
      group
    right_inv := by
      intro x
      apply Subtype.ext
      dsimp
      group
    map_mul' := by
      intro x y
      apply Subtype.ext
      dsimp
      group }
  let eQ : (I ⧸ J.subgroupOf I) ≃ (I ⧸ J.subgroupOf I) :=
    Quotient.congr eI.toEquiv (by
      intro x y
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change (x.1⁻¹ * y.1 ∈ J) ↔
        ((eI x).1⁻¹ * (eI y).1 ∈ J)
      constructor
      · intro h
        have hc := hJ (x.1⁻¹ * y.1) h
        convert hc using 1 <;> dsimp [eI] <;> group
      · intro h
        have hc := hJinv ((eI x).1⁻¹ * (eI y).1) h
        convert hc using 1 <;> dsimp [eI] <;> group)
  have heQ (x : I) : eQ (QuotientGroup.mk x) = QuotientGroup.mk (eI x) := rfl
  have hsa : s⁻¹ • (a : A) = (a : A) := by
    calc
      s⁻¹ • (a : A) = s⁻¹ • (s • (a : A)) := by rw [ha]
      _ = (a : A) := by simp
  have hterm (q : I ⧸ J.subgroupOf I) :
      cosetAction G A I J hJI a (eQ q) =
        s • cosetAction G A I J hJI a q := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      rw [heQ]
      change (s * x.1 * s⁻¹) • (a : A) = s • (x.1 • (a : A))
      calc
        (s * x.1 * s⁻¹) • (a : A) =
            s • (x.1 • (s⁻¹ • (a : A))) := by simp [mul_smul]
        _ = s • (x.1 • (a : A)) := by rw [hsa]
  letI := Fintype.ofFinite (I ⧸ J.subgroupOf I)
  unfold normValue
  calc
    s • (∏ q : I ⧸ J.subgroupOf I, cosetAction G A I J hJI a q) =
        ∏ q : I ⧸ J.subgroupOf I,
          s • cosetAction G A I J hJI a q := by simp only [Finset.smul_prod']
    _ = ∏ q : I ⧸ J.subgroupOf I,
          cosetAction G A I J hJI a (eQ q) := by simp_rw [hterm]
    _ = ∏ q : I ⧸ J.subgroupOf I,
          cosetAction G A I J hJI a q := eQ.prod_comp _


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedNormSelectedFixed.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The inertia norm of a selected-field prime is fixed by that selected
field, because it normalizes both inertia subgroups. -/
theorem DworkFiniteLift.selectedPrime_inertiaNorm_fixed
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (p : Fixed (A := A) (F.fixedField hd_cont hd_surj))
    (s : F.fixedField hd_cont hd_surj) :
    s.1 • ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  let d := D.degree.toMonoidHom
  let I := unramifiedSubgroup d H
  let J := unramifiedSubgroup d L
  let a : fixedSubgroup G A J :=
    ⟨p.1, fun j => p.2
      ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  letI : Finite (I ⧸ J.subgroupOf I) := unramified_quotient_finite d L H
  have hnormalL : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
    intro g hg x hx
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g hx hg
  have hnormalI (g : H) (x : G) (hx : x ∈ I) :
      g.1 * x * g.1⁻¹ ∈ I := by
    refine ⟨H.mul_mem (H.mul_mem g.2 hx.1) (H.inv_mem g.2), ?_⟩
    exact (inferInstance : d.ker.Normal).conj_mem x hx.2 g.1
  have hnormalJ (g : H) (x : G) (hx : x ∈ J) :
      g.1 * x * g.1⁻¹ ∈ J := by
    refine ⟨hnormalL g.1 g.2 x hx.1, ?_⟩
    exact (inferInstance : d.ker.Normal).conj_mem x hx.2 g.1
  let t : H := ⟨s.1, F.fixedField_le hd_cont hd_surj s.2⟩
  have ha : t.1 • (a : A) = (a : A) := p.2 s
  change t.1 • normValue G A I J (unramifiedSubgroup_mono d hLH) a =
    normValue G A I J (unramifiedSubgroup_mono d hLH) a
  exact actual_normValue_fixed_of_normalizer I J
    (unramifiedSubgroup_mono d hLH) t.1
    (hnormalI t) (by
      intro x hx
      simpa using hnormalI t⁻¹ x hx)
    (hnormalJ t) (by
      intro x hx
      simpa using hnormalJ t⁻¹ x hx)
    a ha


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldOrbitPeriod.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The inertia norm of a selected-field prime has period dividing the
actual normalized-degree orbit length. -/
theorem DworkFiniteLift.selectedPrime_inertiaNorm_period
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (p : Fixed (A := A) (F.fixedField hd_cont hd_surj)) (φ : H) :
    let S := F.fixedField hd_cont hd_surj
    let n := (actualNormalizedDegreeImage D H S
      (F.fixedField_le hd_cont hd_surj)).index
    φ.1 ^ n • ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  dsimp only
  let S := F.fixedField hd_cont hd_surj
  let K := actualNormalizedDegreeImage D H S (F.fixedField_le hd_cont hd_surj)
  let n := K.index
  let z : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H) :=
    unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L))
  letI : K.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S (F.fixedField_le hd_cont hd_surj)
  have hmem : D.normalizedDegree H (φ ^ n) ∈ K := by
    rw [map_pow]
    exact K.pow_index_mem (D.normalizedDegree H φ)
  obtain ⟨s, hs, hds⟩ :=
    actualNormalizedDegreeImage_lift D H S
      (F.fixedField_le hd_cont hd_surj) _ hmem
  let sH : H := ⟨s, F.fixedField_le hd_cont hd_surj hs⟩
  let kH : H := φ ^ n * sH⁻¹
  have hkdeg : D.normalizedDegree H kH = 1 := by
    dsimp only [kH]
    rw [map_mul, map_inv]
    change D.normalizedDegree H (φ ^ n) *
      (D.normalizedDegree H sH)⁻¹ = 1
    rw [hds]
    exact mul_inv_cancel _
  have hkI : kH.1 ∈ unramifiedSubgroup D.degree.toMonoidHom H :=
    actualNormalizedDegree_inertia D H kH hkdeg
  have hkfixed : kH.1 • (z : A) = (z : A) := z.2 ⟨kH.1, hkI⟩
  have hsfix : s • (z : A) = (z : A) :=
    F.selectedPrime_inertiaNorm_fixed hd_cont hd_surj p ⟨s, hs⟩
  change φ.1 ^ n • (z : A) = (z : A)
  calc
    φ.1 ^ n • (z : A) = (kH.1 * s) • (z : A) := by
      congr 1
      change φ.1 ^ n = (φ.1 ^ n * s⁻¹) * s
      group
    _ = kH.1 • (s • (z : A)) := mul_smul _ _ _
    _ = (z : A) := by rw [hsfix, hkfixed]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FrobeniusOrbitRepetition.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- A periodic action orbit can be repeated to any divisible length. -/
theorem actual_smulOrbitProduct_repetition
    (φ : G) (x : A) (n e : ℕ) (hdiv : n ∣ e)
    (hperiod : φ ^ n • x = x) :
    (∏ i ∈ Finset.range e, φ ^ i • x) =
      (∏ i ∈ Finset.range n, φ ^ i • x) ^ (e / n) := by
  let f : A →* A := MulDistribMulAction.toMonoidHom A φ
  have hperiodf : (f : A → A)^[n] x = x := by
    change (φ • ·)^[n] x = x
    rw [smul_iterate_apply]
    exact hperiod
  have hprod (m : ℕ) :
      (∏ i ∈ Finset.range m, φ ^ i • x) = actualPowerProduct f m x := by
    unfold actualPowerProduct
    apply Finset.prod_congr rfl
    intro i _
    change φ ^ i • x = (φ • ·)^[i] x
    rw [smul_iterate_apply]
  have he : n * (e / n) = e := by
    simpa only [mul_comm] using Nat.div_mul_cancel hdiv
  calc
    (∏ i ∈ Finset.range e, φ ^ i • x) = actualPowerProduct f e x := hprod e
    _ = actualPowerProduct f (n * (e / n)) x := by rw [he]
    _ = (actualPowerProduct f n x) ^ (e / n) :=
      actualPowerProduct_mul_period f n (e / n) x hperiodf
    _ = (∏ i ∈ Finset.range n, φ ^ i • x) ^ (e / n) := by rw [hprod n]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SelectedFieldFullFrobeniusNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The actual selected-field norm of its powered prime is the full
Frobenius product of length equal to the chosen lift exponent. -/
theorem DworkFiniteLift.targetPrime_norm_fullFrobeniusOrbit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ((openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range F.exponent,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨(F.chosenPrime hd_cont hd_surj v).1, fun j =>
              (F.chosenPrime hd_cont hd_surj v).2
                ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  let S := F.fixedField hd_cont hd_surj
  let n := (actualNormalizedDegreeImage D H S
    (F.fixedField_le hd_cont hd_surj)).index
  let z : A :=
    ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨(F.chosenPrime hd_cont hd_surj v).1, fun j =>
        (F.chosenPrime hd_cont hd_surj v).2
          ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A)
  have hdiv : n ∣ F.exponent :=
    F.selectedField_orbitLength_dvd_exponent hd_cont hd_surj φ hφ
  have hperiod : φ.1 ^ n • z = z :=
    F.selectedPrime_inertiaNorm_period hd_cont hd_surj
      (F.chosenPrime hd_cont hd_surj v) φ
  have hnorm := F.targetPrime_norm_orbit_repetition hd_cont hd_surj
    hsupport v φ hφ
  change ((openNorm S H (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) =
    (∏ i ∈ Finset.range n, φ.1 ^ i • z) ^ (F.exponent / n) at hnorm
  have hrepeat := actual_smulOrbitProduct_repetition φ.1 z n
    F.exponent hdiv hperiod
  exact hnorm.trans hrepeat.symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ThreePrimeOrbitCoboundary.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

variable {B : Type*} [CommGroup B]

/-- The alternating three-prime orbit product has the exact Frobenius
coboundary determined by the three finite remainders. -/
theorem actual_threePrimeOrbit_coboundary
    (φ τ₁ τ₄ : B →* B) (e₁ e₂ : ℕ) (p₁ p₃ p₄ : B)
    (h₁ : (φ : B → B)^[e₁] p₁ = τ₁ p₁)
    (h₄ : (φ : B → B)^[e₂] p₄ = τ₄ p₄)
    (h₃ : (φ : B → B)^[e₁ + e₂] p₃ = τ₄ (τ₁ p₃)) :
    let u := actualPowerProduct φ e₂ p₄ *
      actualPowerProduct φ e₁ p₁ *
      (actualPowerProduct φ (e₁ + e₂) p₃)⁻¹
    φ u * u⁻¹ =
      (τ₄ p₄ * p₄⁻¹) * (τ₁ p₁ * p₁⁻¹) *
        (p₃ * (τ₄ (τ₁ p₃))⁻¹) := by
  dsimp only
  let s₄ := actualPowerProduct φ e₂ p₄
  let s₁ := actualPowerProduct φ e₁ p₁
  let s₃ := actualPowerProduct φ (e₁ + e₂) p₃
  have hc₄ := actualPowerProduct_coboundary φ e₂ p₄
  have hc₁ := actualPowerProduct_coboundary φ e₁ p₁
  have hc₃ := actualPowerProduct_coboundary φ (e₁ + e₂) p₃
  change φ (s₄ * s₁ * s₃⁻¹) * (s₄ * s₁ * s₃⁻¹)⁻¹ = _
  calc
    φ (s₄ * s₁ * s₃⁻¹) * (s₄ * s₁ * s₃⁻¹)⁻¹ =
        (φ s₄ * s₄⁻¹) * (φ s₁ * s₁⁻¹) *
          (φ s₃ * s₃⁻¹)⁻¹ := by
            simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = ((φ : B → B)^[e₂] p₄ * p₄⁻¹) *
        ((φ : B → B)^[e₁] p₁ * p₁⁻¹) *
          (((φ : B → B)^[e₁ + e₂] p₃ * p₃⁻¹))⁻¹ := by
            rw [hc₄, hc₁, hc₃]
    _ = (τ₄ p₄ * p₄⁻¹) * (τ₁ p₁ * p₁⁻¹) *
          (p₃ * (τ₄ (τ₁ p₃))⁻¹) := by
            rw [h₁, h₄, h₃]
            group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualThreeOrbitCorrection.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The alternating orbit product satisfies the three unit-correction
equation when the remainders factor in the group action. -/
theorem actual_threeOrbit_correctionEquation
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ τ₁ τ₄ : H) (e₁ e₂ : ℕ)
    (p₁ p₃ p₄ : Fixed (A := A) W)
    (h₁ : ((actualFixedAction H W hWH hnormal φ :
      Fixed (A := A) W → Fixed (A := A) W)^[e₁] p₁) =
      actualFixedAction H W hWH hnormal τ₁ p₁)
    (h₄ : ((actualFixedAction H W hWH hnormal φ :
      Fixed (A := A) W → Fixed (A := A) W)^[e₂] p₄) =
      actualFixedAction H W hWH hnormal τ₄ p₄)
    (h₃ : ((actualFixedAction H W hWH hnormal φ :
      Fixed (A := A) W → Fixed (A := A) W)^[e₁ + e₂] p₃) =
      actualFixedAction H W hWH hnormal τ₄
        (actualFixedAction H W hWH hnormal τ₁ p₃)) :
    let φW := actualFixedAction H W hWH hnormal φ
    let τ₁W := actualFixedAction H W hWH hnormal τ₁
    let τ₄W := actualFixedAction H W hWH hnormal τ₄
    let u := actualPowerProduct φW e₂ p₄ *
      actualPowerProduct φW e₁ p₁ *
      (actualPowerProduct φW (e₁ + e₂) p₃)⁻¹
    φW u * u⁻¹ =
      (τ₄W (p₄ * p₃⁻¹) * (p₄ * p₃⁻¹)⁻¹) *
      (τ₁W (p₁ * p₃⁻¹) * (p₁ * p₃⁻¹)⁻¹) *
      (τ₄W (p₃ * (τ₁W p₃)⁻¹) *
        (p₃ * (τ₁W p₃)⁻¹)⁻¹) := by
  dsimp only
  rw [actual_threePrimeOrbit_coboundary
    (actualFixedAction H W hWH hnormal φ)
    (actualFixedAction H W hWH hnormal τ₁)
    (actualFixedAction H W hWH hnormal τ₄)
    e₁ e₂ p₁ p₃ p₄ h₁ h₄ h₃]
  exact actual_threeCorrection_actionIdentity H W hWH hnormal τ₁ τ₄ p₁ p₃ p₄


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteFrobeniusRemainders.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The degree-zero remainder of a positive lift relative to a degree-one
arithmetic Frobenius. -/
def DworkFiniteLift.actualRemainder
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (φ : H) : H :=
  φ ^ F.exponent * F.lift⁻¹

theorem DworkFiniteLift.actualRemainder_in_inertia
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    (F.actualRemainder φ).1 ∈
      unramifiedSubgroup D.degree.toMonoidHom H := by
  apply actualNormalizedDegree_inertia D H (F.actualRemainder φ)
  change D.normalizedDegree H (φ ^ F.exponent * F.lift⁻¹) = 1
  rw [map_mul, map_pow, map_inv, hφ, F.normalized_degree]
  change Multiplicative.ofAdd (1 : ZP P) ^ F.exponent *
    ((zpIntegralTarget P).positive F.exponent)⁻¹ = 1
  rw [zp_positive_eq_pow_one P F.exponent]
  exact mul_inv_cancel _

theorem DworkFiniteLift.actualRemainder_action_fixed
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (φ : H) (p : Fixed (A := A) (F.fixedField hd_cont hd_surj)) :
    (F.actualRemainder φ).1 • (p : A) = φ.1 ^ F.exponent • (p : A) := by
  have hfix : F.lift.1 • (p : A) = (p : A) :=
    p.2 ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩
  have hfixinv : F.lift.1⁻¹ • (p : A) = (p : A) := by
    calc
      F.lift.1⁻¹ • (p : A) = F.lift.1⁻¹ • (F.lift.1 • (p : A)) := by rw [hfix]
      _ = (p : A) := by simp
  change (φ.1 ^ F.exponent * F.lift.1⁻¹) • (p : A) = _
  rw [mul_smul, hfixinv]

/-- The remainder of the product lift factors through the conjugated
second lift, in the order required by the left action. -/
theorem DworkFiniteLift.actualRemainder_mul
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂) (φ : H) :
    (F₁.mul F₂).actualRemainder φ =
      (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ *
        F₁.actualRemainder φ := by
  apply Subtype.ext
  simp only [DworkFiniteLift.actualRemainder,
    DworkFiniteLift.mul_exponent, DworkFiniteLift.mul_lift,
    DworkFiniteLift.conjugate_exponent, DworkFiniteLift.conjugate_lift,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
  rw [pow_add]
  group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualRemainderOrbitActions.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The three actual remainder actions satisfy the orbit-endpoint
identities after putting the second prime in its conjugated field. -/
theorem DworkFiniteLift.actual_threeRemainder_orbitActions
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ : H)
    (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
    (hW₄ : W ≤ (F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj)
    (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj)
    (p₁ : Fixed (A := A) (F₁.fixedField hd_cont hd_surj))
    (p₄ : Fixed (A := A)
      ((F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj))
    (p₃ : Fixed (A := A) ((F₁.mul F₂).fixedField hd_cont hd_surj)) :
    let φW := actualFixedAction H W hWH hnormal φ
    let τ₁W := actualFixedAction H W hWH hnormal (F₁.actualRemainder φ)
    let τ₄W := actualFixedAction H W hWH hnormal
      ((F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ)
    let a₁ := actualFixedInclusion W _ hW₁ p₁
    let a₄ := actualFixedInclusion W _ hW₄ p₄
    let a₃ := actualFixedInclusion W _ hW₃ p₃
    (φW : Fixed (A := A) W → Fixed (A := A) W)^[F₁.exponent] a₁ =
      τ₁W a₁ ∧
    (φW : Fixed (A := A) W → Fixed (A := A) W)^[F₂.exponent] a₄ =
      τ₄W a₄ ∧
    (φW : Fixed (A := A) W → Fixed (A := A) W)^[F₁.exponent + F₂.exponent] a₃ =
      τ₄W (τ₁W a₃) := by
  dsimp only
  have hiter (n : ℕ) (a : Fixed (A := A) W) :
      (((actualFixedAction H W hWH hnormal φ :
        Fixed (A := A) W → Fixed (A := A) W)^[n] a : Fixed (A := A) W) : A) =
        φ.1 ^ n • (a : A) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        change φ.1 • (((actualFixedAction H W hWH hnormal φ :
          Fixed (A := A) W → Fixed (A := A) W)^[n] a : Fixed (A := A) W) : A) = _
        rw [ih, ← mul_smul, pow_succ]
        congr 1
        group
  constructor
  · apply Subtype.ext
    simpa only [actualFixedAction_coe, actualFixedInclusion_coe,
      hiter] using F₁.actualRemainder_action_fixed hd_cont hd_surj φ p₁ |>.symm
  constructor
  · apply Subtype.ext
    simpa only [actualFixedAction_coe, actualFixedInclusion_coe,
      hiter, DworkFiniteLift.conjugate_exponent] using
      (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder_action_fixed
        hd_cont hd_surj φ p₄ |>.symm
  · apply Subtype.ext
    have hm := F₁.actualRemainder_mul F₂ φ
    have ha := (F₁.mul F₂).actualRemainder_action_fixed
      hd_cont hd_surj φ p₃
    change (((F₁.mul F₂).actualRemainder φ : H) : G) • (p₃ : A) =
      φ.1 ^ (F₁.exponent + F₂.exponent) • (p₃ : A) at ha
    rw [hm] at ha
    rw [Subgroup.coe_mul, mul_smul] at ha
    simpa only [actualFixedAction_coe, actualFixedInclusion_coe,
      hiter] using ha.symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedNormEquivariance.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The genuine unramified coset norm commutes with H-action when L is
normal in H. -/
theorem actual_unramifiedNorm_equivariant
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (g : H) (a : fixedSubgroup G A (unramifiedSubgroup d L)) :
    ∃ a' : fixedSubgroup G A (unramifiedSubgroup d L),
      (a' : A) = g.1 • (a : A) ∧
      ((unramifiedNorm d L H hLH a' :
        fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
        g.1 • ((unramifiedNorm d L H hLH a :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) := by
  let I := unramifiedSubgroup d H
  let J := unramifiedSubgroup d L
  letI : Finite (I ⧸ J.subgroupOf I) := unramified_quotient_finite d L H
  have hnormalL : ∀ x ∈ L, g.1 * x * g.1⁻¹ ∈ L := by
    intro x hx
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g hx g.2
  have hJ : ∀ x ∈ J, g.1 * x * g.1⁻¹ ∈ J := by
    intro x hx
    refine ⟨hnormalL x hx.1, ?_⟩
    exact (inferInstance : d.ker.Normal).conj_mem x hx.2 g.1
  have hJinv : ∀ x ∈ J, g.1⁻¹ * x * g.1 ∈ J := by
    intro x hx
    have hnormalInv : (g⁻¹).1 * x * (g⁻¹).1⁻¹ ∈ J := by
      refine ⟨?_, ?_⟩
      · exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g⁻¹ hx.1 (g⁻¹).2
      · exact (inferInstance : d.ker.Normal).conj_mem x hx.2 (g⁻¹).1
    simpa using hnormalInv
  let a' : fixedSubgroup G A J :=
    ⟨g.1 • (a : A), by
      intro j
      have hj : g.1⁻¹ * j.1 * g.1 ∈ J := hJinv j.1 j.2
      have hfix := a.2 ⟨g.1⁻¹ * j.1 * g.1, hj⟩
      change j.1 • (g.1 • (a : A)) = g.1 • (a : A)
      calc
        j.1 • (g.1 • (a : A)) =
            (j.1 * g.1) • (a : A) := (mul_smul _ _ _).symm
        _ = (g.1 * (g.1⁻¹ * j.1 * g.1)) • (a : A) := by
              congr 1
              group
        _ = g.1 • ((g.1⁻¹ * j.1 * g.1) • (a : A)) := mul_smul _ _ _
        _ = g.1 • (a : A) := by rw [hfix]⟩
  refine ⟨a', rfl, ?_⟩
  change normValue G A I J (unramifiedSubgroup_mono d hLH) a' =
    g.1 • normValue G A I J (unramifiedSubgroup_mono d hLH) a
  let eI : I ≃* I := {
    toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹, by
      refine ⟨H.mul_mem (H.mul_mem g.2 x.2.1) (H.inv_mem g.2), ?_⟩
      exact (inferInstance : d.ker.Normal).conj_mem x.1 x.2.2 g.1⟩
    invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1, by
      refine ⟨H.mul_mem (H.mul_mem (H.inv_mem g.2) x.2.1) g.2, ?_⟩
      simpa using (inferInstance : d.ker.Normal).conj_mem x.1 x.2.2 (g⁻¹).1⟩
    left_inv := by intro x; apply Subtype.ext; dsimp; group
    right_inv := by intro x; apply Subtype.ext; dsimp; group
    map_mul' := by intro x y; apply Subtype.ext; dsimp; group }
  let eQ : (I ⧸ J.subgroupOf I) ≃ (I ⧸ J.subgroupOf I) :=
    Quotient.congr eI.toEquiv (by
      intro x y
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change (x.1⁻¹ * y.1 ∈ J) ↔
        ((eI x).1⁻¹ * (eI y).1 ∈ J)
      constructor
      · intro h
        have hc := hJ (x.1⁻¹ * y.1) h
        convert hc using 1 <;> dsimp [eI] <;> group
      · intro h
        have hc := hJinv ((eI x).1⁻¹ * (eI y).1) h
        convert hc using 1 <;> dsimp [eI] <;> group)
  have heQ (x : I) : eQ (QuotientGroup.mk x) = QuotientGroup.mk (eI x) := rfl
  have hterm (q : I ⧸ J.subgroupOf I) :
      cosetAction G A I J (unramifiedSubgroup_mono d hLH) a' (eQ q) =
        g.1 • cosetAction G A I J (unramifiedSubgroup_mono d hLH) a q := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      rw [heQ]
      change (g.1 * x.1 * g.1⁻¹) • (g.1 • (a : A)) =
        g.1 • (x.1 • (a : A))
      simp only [mul_smul, inv_smul_smul]
  letI := Fintype.ofFinite (I ⧸ J.subgroupOf I)
  unfold normValue
  calc
    (∏ q : I ⧸ J.subgroupOf I,
        cosetAction G A I J (unramifiedSubgroup_mono d hLH) a' q) =
      ∏ q : I ⧸ J.subgroupOf I,
        cosetAction G A I J (unramifiedSubgroup_mono d hLH) a' (eQ q) :=
          (eQ.prod_comp _).symm
    _ = ∏ q : I ⧸ J.subgroupOf I,
        g.1 • cosetAction G A I J (unramifiedSubgroup_mono d hLH) a q := by
          simp_rw [hterm]
    _ = g.1 • (∏ q : I ⧸ J.subgroupOf I,
        cosetAction G A I J (unramifiedSubgroup_mono d hLH) a q) := by
          simp only [Finset.smul_prod']


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301InertiaNormRemainderAction.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Frobenius and the degree-zero remainder have the same action on the
actual inertia norm of a selected-field prime. -/
theorem DworkFiniteLift.inertiaNorm_remainder_action
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (φ : H) (p : Fixed (A := A) (F.fixedField hd_cont hd_surj)) :
    (F.actualRemainder φ).1 •
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨p.1, fun j => p.2
          ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
    φ.1 ^ F.exponent •
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨p.1, fun j => p.2
          ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  let a : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L) :=
    ⟨p.1, fun j => p.2
      ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let N : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L) →*
      fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H) :=
    unramifiedNorm D.degree.toMonoidHom L H hLH
  let τ := F.actualRemainder φ
  have hfix : F.lift.1 • (a : A) = (a : A) :=
    p.2 ⟨F.lift.1, F.lift_mem_fixedField hd_cont hd_surj⟩
  have hfixN : F.lift.1 • ((N a : fixedSubgroup G A _) : A) =
      ((N a : fixedSubgroup G A _) : A) := by
    obtain ⟨a', ha', hNa'⟩ := actual_unramifiedNorm_equivariant
      D.degree.toMonoidHom H L hLH F.lift a
    have haa : a' = a := Subtype.ext (ha'.trans hfix)
    rw [haa] at hNa'
    exact hNa'.symm
  have hfixNinv : F.lift.1⁻¹ • ((N a : fixedSubgroup G A _) : A) =
      ((N a : fixedSubgroup G A _) : A) := by
    calc
      F.lift.1⁻¹ • ((N a : fixedSubgroup G A _) : A) =
        F.lift.1⁻¹ • (F.lift.1 • ((N a : fixedSubgroup G A _) : A)) := by
          rw [hfixN]
      _ = ((N a : fixedSubgroup G A _) : A) := by simp
  change τ.1 • ((N a : fixedSubgroup G A _) : A) =
    φ.1 ^ F.exponent • ((N a : fixedSubgroup G A _) : A)
  change (φ.1 ^ F.exponent * F.lift.1⁻¹) •
    ((N a : fixedSubgroup G A _) : A) = _
  rw [mul_smul, hfixNinv]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ActualInertiaOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The genuine inertia norm maps a Frobenius orbit product to the orbit
product of the genuine inertia norms. -/
theorem actual_unramifiedNorm_frobeniusOrbit
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (φ : H) (n : ℕ)
    (a : fixedSubgroup G A (unramifiedSubgroup d L))
    (aOrbit : Fin n → fixedSubgroup G A (unramifiedSubgroup d L))
    (haOrbit : ∀ i, (aOrbit i : A) = φ.1 ^ (i : ℕ) • (a : A)) :
    ((unramifiedNorm d L H hLH (∏ i, aOrbit i) :
      fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
      ∏ i : Fin n, φ.1 ^ (i : ℕ) •
        ((unramifiedNorm d L H hLH a :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) := by
  let N : fixedSubgroup G A (unramifiedSubgroup d L) →*
      fixedSubgroup G A (unramifiedSubgroup d H) :=
    unramifiedNorm d L H hLH
  rw [map_prod]
  change (↑(∏ i : Fin n, N (aOrbit i)) : A) = _
  change ((fixedSubgroup G A (unramifiedSubgroup d H)).subtype
    (∏ i : Fin n, N (aOrbit i)) : A) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨a', ha', hNa'⟩ := actual_unramifiedNorm_equivariant
    d H L hLH (φ ^ (i : ℕ)) a
  have heq : a' = aOrbit i := Subtype.ext (ha'.trans (haOrbit i).symm)
  rw [heq] at hNa'
  exact hNa'


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301AlternatingThreePrimeNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The alternating lower-unramified orbit product has norm equal to the
alternating product of the three actual selected-field prime norms. -/
theorem actual_alternatingThreePrimeNorm
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (φ : H) (e₁ e₂ : ℕ)
    (p₁ p₃ p₄ : fixedSubgroup G A (unramifiedSubgroup d L))
    (orbit₁ : Fin e₁ → fixedSubgroup G A (unramifiedSubgroup d L))
    (orbit₄ : Fin e₂ → fixedSubgroup G A (unramifiedSubgroup d L))
    (orbit₃ : Fin (e₁ + e₂) →
      fixedSubgroup G A (unramifiedSubgroup d L))
    (h₁ : ∀ i, (orbit₁ i : A) = φ.1 ^ (i : ℕ) • (p₁ : A))
    (h₄ : ∀ i, (orbit₄ i : A) = φ.1 ^ (i : ℕ) • (p₄ : A))
    (h₃ : ∀ i, (orbit₃ i : A) = φ.1 ^ (i : ℕ) • (p₃ : A)) :
    let N := unramifiedNorm d L H hLH
    ((N ((∏ i, orbit₄ i) * (∏ i, orbit₁ i) *
      (∏ i, orbit₃ i)⁻¹) :
      fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
      (∏ i ∈ Finset.range e₂,
        φ.1 ^ i • ((N p₄ : fixedSubgroup G A _) : A)) *
      (∏ i ∈ Finset.range e₁,
        φ.1 ^ i • ((N p₁ : fixedSubgroup G A _) : A)) *
      (∏ i ∈ Finset.range (e₁ + e₂),
        φ.1 ^ i • ((N p₃ : fixedSubgroup G A _) : A))⁻¹ := by
  dsimp only
  let N : fixedSubgroup G A (unramifiedSubgroup d L) →*
      fixedSubgroup G A (unramifiedSubgroup d H) :=
    unramifiedNorm d L H hLH
  have hn₁ := actual_unramifiedNorm_frobeniusOrbit d H L hLH φ e₁ p₁ orbit₁ h₁
  have hn₄ := actual_unramifiedNorm_frobeniusOrbit d H L hLH φ e₂ p₄ orbit₄ h₄
  have hn₃ := actual_unramifiedNorm_frobeniusOrbit d H L hLH φ
    (e₁ + e₂) p₃ orbit₃ h₃
  change ((N ((∏ i, orbit₄ i) * (∏ i, orbit₁ i) *
      (∏ i, orbit₃ i)⁻¹) : fixedSubgroup G A _) : A) = _
  rw [map_mul, map_mul, map_inv]
  change (((N (∏ i, orbit₄ i) : fixedSubgroup G A _) : A) *
    ((N (∏ i, orbit₁ i) : fixedSubgroup G A _) : A) *
    ((N (∏ i, orbit₃ i) : fixedSubgroup G A _) : A)⁻¹) = _
  rw [hn₄, hn₁, hn₃]
  rw [Fin.prod_univ_eq_prod_range
      (fun i : ℕ => φ.1 ^ i • ((N p₄ : fixedSubgroup G A _) : A)) e₂,
    Fin.prod_univ_eq_prod_range
      (fun i : ℕ => φ.1 ^ i • ((N p₁ : fixedSubgroup G A _) : A)) e₁,
    Fin.prod_univ_eq_prod_range
      (fun i : ℕ => φ.1 ^ i • ((N p₃ : fixedSubgroup G A _) : A)) (e₁ + e₂)]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatedTargetPrimeNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The conjugate of the selected target prime has exactly the original
upper-field norm, with the powered exponent preserved. -/
theorem DworkFiniteLift.conjugatedTargetPrime_same_norm
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q) (s : H)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom) :
    let S := F.fixedField hd_cont hd_surj
    let T := (F.conjugate s).fixedField hd_cont hd_surj
    let hTU : T = OrbitFunctor.conjugate G s.1 S :=
      F.conjugate_fixedField s hd_cont hd_surj
    let πc : Fixed (A := A) T :=
      cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) hTU.symm)
        (actualFixedConjugate s.1 S (F.chosenPrime hd_cont hd_surj v))
    openNorm T H ((F.conjugate s).fixedField_le hd_cont hd_surj)
      (πc ^ ((F.exponent * D.residueDegree H.toSubgroup) /
        D.residueDegree S.toSubgroup)) =
      openNorm S H (F.fixedField_le hd_cont hd_surj)
        (F.targetPrime hd_cont hd_surj v) := by
  dsimp only
  let S := F.fixedField hd_cont hd_surj
  let T := (F.conjugate s).fixedField hd_cont hd_surj
  let U := OrbitFunctor.conjugate G s.1 S
  have hTU : T = U := F.conjugate_fixedField s hd_cont hd_surj
  let πc : Fixed (A := A) T :=
    cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) hTU.symm)
      (actualFixedConjugate s.1 S (F.chosenPrime hd_cont hd_surj v))
  let k := (F.exponent * D.residueDegree H.toSubgroup) /
    D.residueDegree S.toSubgroup
  have hπ : openNorm T H ((F.conjugate s).fixedField_le hd_cont hd_surj)
      πc = openNorm S H (F.fixedField_le hd_cont hd_surj)
        (F.chosenPrime hd_cont hd_surj v) := by
    let hUH : U ≤ H := actual_conjugate_le_upper H S
      (F.fixedField_le hd_cont hd_surj) s
    have htransport : ∀ (T' : OpenSubgroup G) (e : U = T')
        (hT'H : T' ≤ H) (x : Fixed (A := A) U),
        openNorm T' H hT'H
          (cast (congrArg (fun V : OpenSubgroup G => (Fixed (A := A) V : Type _)) e) x) =
        openNorm U H hUH x := by
      intro T' e hT'H x
      cases e
      rfl
    exact (htransport T hTU.symm
      ((F.conjugate s).fixedField_le hd_cont hd_surj)
      (actualFixedConjugate s.1 S (F.chosenPrime hd_cont hd_surj v))).trans
      (actual_openNorm_conjugate_eq H S
        (F.fixedField_le hd_cont hd_surj) s
        (F.chosenPrime hd_cont hd_surj v))
  rw [map_pow, hπ]
  exact (F.targetPrime_openNorm_pow hd_cont hd_surj v).symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedOrbitFamily.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Every finite Frobenius orbit of an unramified fixed element can be
represented in the same lower fixed subgroup. -/
theorem actual_exists_unramifiedOrbitFamily
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (φ : H) (n : ℕ)
    (a : fixedSubgroup G A (unramifiedSubgroup d L)) :
    ∃ orbit : Fin n → fixedSubgroup G A (unramifiedSubgroup d L),
      ∀ i, (orbit i : A) = φ.1 ^ (i : ℕ) • (a : A) := by
  classical
  let orbit : Fin n → fixedSubgroup G A (unramifiedSubgroup d L) :=
    fun i => Classical.choose
      (actual_unramifiedNorm_equivariant d H L hLH (φ ^ (i : ℕ)) a)
  refine ⟨orbit, ?_⟩
  intro i
  have h := (Classical.choose_spec
    (actual_unramifiedNorm_equivariant d H L hLH (φ ^ (i : ℕ)) a)).1
  simpa only [Subgroup.coe_pow] using h


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ThreePrimeNormWitness.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The three powered selected-field prime norms have an exact preimage
under the genuine lower-to-upper unramified norm. -/
theorem DworkFiniteLift.threePrimeNorm_unramifiedWitness
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ u : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L),
      ((unramifiedNorm D.degree.toMonoidHom L H hLH u :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) *
          ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A))) := by
  let F₃ := F₁.mul F₂
  let d := D.degree.toMonoidHom
  let p₁ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₁.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₁.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₁.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₂ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₂.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₂.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₂.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₃ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₃.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₃.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₃.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  obtain ⟨orbit₁, h₁⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ F₁.exponent p₁
  obtain ⟨orbit₂, h₂⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ F₂.exponent p₂
  obtain ⟨orbit₃, h₃⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ (F₁.exponent + F₂.exponent) p₃
  let u := (∏ i, orbit₃ i)⁻¹ *
    ((∏ i, orbit₁ i) * (∏ i, orbit₂ i))
  refine ⟨u, ?_⟩
  have hnorm := actual_alternatingThreePrimeNorm d H L hLH φ
    F₁.exponent F₂.exponent p₁ p₃ p₂
    orbit₁ orbit₂ orbit₃ h₁ h₂ h₃
  have hn₁ := F₁.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₂ := F₂.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₃ := F₃.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  change ((unramifiedNorm d L H hLH u :
    fixedSubgroup G A (unramifiedSubgroup d H)) : A) = _
  change (((unramifiedNorm d L H hLH
      ((∏ i, orbit₂ i) * (∏ i, orbit₁ i) *
        (∏ i, orbit₃ i)⁻¹) : fixedSubgroup G A _) : A)) = _ at hnorm
  rw [show u = (∏ i, orbit₂ i) * (∏ i, orbit₁ i) *
    (∏ i, orbit₃ i)⁻¹ by dsimp [u]; ac_rfl]
  rw [hnorm]
  have hn₃' :
      (((openNorm (F₃.fixedField hd_cont hd_surj) H
        (F₃.fixedField_le hd_cont hd_surj)
        (F₃.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)) =
      ∏ i ∈ Finset.range (F₁.exponent + F₂.exponent),
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₃ :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) := by
    simpa only [F₃, d, p₃, DworkFiniteLift.mul_exponent] using hn₃
  rw [← hn₂, ← hn₁, ← hn₃']
  ac_rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301AlternatingOrbitUnit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

variable {B C : Type*} [CommGroup B] [CommGroup C]

/-- Three valuation-one primes give a unit after the Frobenius orbit
lengths cancel as e₂ + e₁ − (e₁ + e₂). -/
theorem actual_alternatingOrbit_is_unit
    (φ : B →* B) (v : B →* C)
    (e₁ e₂ : ℕ) (p₁ p₃ p₄ : B) (t : C)
    (hp₁ : v p₁ = t) (hp₃ : v p₃ = t) (hp₄ : v p₄ = t)
    (hequiv : ∀ x, v (φ x) = v x) :
    v (actualPowerProduct φ e₂ p₄ *
      actualPowerProduct φ e₁ p₁ *
      (actualPowerProduct φ (e₁ + e₂) p₃)⁻¹) = 1 := by
  have hiter (n : ℕ) (x : B) : v ((φ : B → B)^[n] x) = v x := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', hequiv, ih]
  have hprod (n : ℕ) (x : B) :
      v (actualPowerProduct φ n x) = (v x) ^ n := by
    unfold actualPowerProduct
    rw [map_prod]
    simp_rw [hiter]
    simp
  rw [map_mul, map_mul, map_inv,
    hprod, hprod, hprod, hp₁, hp₃, hp₄]
  rw [pow_add]
  group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CommonStageOrbitUnit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The alternating Frobenius orbit product of three normalized primes is
a unit at any common normal finite stage. -/
theorem actual_commonStage_alternatingOrbit_unit
    (d : G →* Multiplicative (ZP P)) (hd : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ : H) (e₁ e₂ : ℕ)
    (p₁ p₃ p₄ : Fixed (A := A) W)
    (hp₁ : v.normalizedHom hd W p₁ = Multiplicative.ofAdd (1 : ZP P))
    (hp₃ : v.normalizedHom hd W p₃ = Multiplicative.ofAdd (1 : ZP P))
    (hp₄ : v.normalizedHom hd W p₄ = Multiplicative.ofAdd (1 : ZP P)) :
    v.normalizedHom hd W
      (actualPowerProduct (actualFixedAction H W hWH hnormal φ) e₂ p₄ *
       actualPowerProduct (actualFixedAction H W hWH hnormal φ) e₁ p₁ *
       (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          (e₁ + e₂) p₃)⁻¹) = 1 := by
  apply actual_alternatingOrbit_is_unit
    (actualFixedAction H W hWH hnormal φ)
    (v.normalizedHom hd W) e₁ e₂ p₁ p₃ p₄
    (Multiplicative.ofAdd (1 : ZP P)) hp₁ hp₃ hp₄
  intro x
  exact actual_normalizedHom_fixedAction hd v H W hWH hnormal φ x


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteThreeOrbitCorrection.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The actual selected lifts yield the corrected three-unit equation
at any common normal stage inside their three fixed fields. -/
theorem DworkFiniteLift.actual_concreteThreeOrbitCorrection
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ : H)
    (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
    (hW₄ : W ≤ (F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj)
    (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj)
    (p₄ : Fixed (A := A)
      ((F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj))
    (hp₁ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P))
    (hp₄W : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₄ p₄) =
      Multiplicative.ofAdd (1 : ZP P))
    (hp₃ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₃
        ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P)) :
    let φW := actualFixedAction H W hWH hnormal φ
    let τ₁ := F₁.actualRemainder φ
    let τ₄ := (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ
    let p₁ := actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
    let p₄W := actualFixedInclusion W _ hW₄ p₄
    let p₃ := actualFixedInclusion W _ hW₃
      ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
    let u := actualPowerProduct φW F₂.exponent p₄W *
      actualPowerProduct φW F₁.exponent p₁ *
      (actualPowerProduct φW (F₁.exponent + F₂.exponent) p₃)⁻¹
    let c₄ := p₄W * p₃⁻¹
    let c₁ := p₁ * p₃⁻¹
    let c₃ := p₃ *
      (actualFixedAction H W hWH hnormal τ₁ p₃)⁻¹
    v.normalizedHom hd_surj W u = 1 ∧
      v.normalizedHom hd_surj W c₄ = 1 ∧
      v.normalizedHom hd_surj W c₁ = 1 ∧
      v.normalizedHom hd_surj W c₃ = 1 ∧
      φW u * u⁻¹ =
        (actualFixedAction H W hWH hnormal τ₄ c₄ * c₄⁻¹) *
        (actualFixedAction H W hWH hnormal τ₁ c₁ * c₁⁻¹) *
        (actualFixedAction H W hWH hnormal τ₄ c₃ * c₃⁻¹) := by
  dsimp only
  let p₁ := actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
  let p₄W := actualFixedInclusion W _ hW₄ p₄
  let p₃ := actualFixedInclusion W _ hW₃
    ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
  have hunit := actual_commonStage_alternatingOrbit_unit
    D.degree.toMonoidHom hd_surj v H W hWH hnormal φ
    F₁.exponent F₂.exponent p₁ p₃ p₄W hp₁ hp₃ hp₄W
  have hvals₄ : v.normalizedHom hd_surj W (p₄W * p₃⁻¹) = 1 := by
    rw [map_mul, map_inv, hp₄W, hp₃]
    exact mul_inv_cancel _
  have hvals₁ : v.normalizedHom hd_surj W (p₁ * p₃⁻¹) = 1 := by
    rw [map_mul, map_inv, hp₁, hp₃]
    exact mul_inv_cancel _
  have hvals₃ : v.normalizedHom hd_surj W
      (p₃ * (actualFixedAction H W hWH hnormal (F₁.actualRemainder φ) p₃)⁻¹) = 1 := by
    rw [map_mul, map_inv,
      actual_normalizedHom_fixedAction hd_surj v H W hWH hnormal,
      mul_inv_cancel]
  refine ⟨hunit, hvals₄, hvals₁, hvals₃, ?_⟩
  obtain ⟨h₁, h₄, h₃⟩ :=
    F₁.actual_threeRemainder_orbitActions F₂ hd_cont hd_surj
      W hWH hnormal φ hW₁ hW₄ hW₃
      (F₁.chosenPrime hd_cont hd_surj v) p₄
      ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
  exact actual_threeOrbit_correctionEquation H W hWH hnormal φ
    (F₁.actualRemainder φ)
    ((F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ)
    F₁.exponent F₂.exponent p₁ p₃ p₄W h₁ h₄ h₃


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatedCommonOrbitStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A common normal finite stage inside L for F1, F3, and the conjugated F2. -/
theorem DworkFiniteLift.exists_conjugatedCommonOrbitStage
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (φ : H) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
      (hW₄ : W ≤ (F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj)
      (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj), True := by
  let Fc := F₂.conjugate (φ ^ F₁.exponent)
  let S₁ := F₁.fixedField hd_cont hd_surj
  let S₃ := (F₁.mul F₂).fixedField hd_cont hd_surj
  let S₄ := Fc.fixedField hd_cont hd_surj
  have hS₁H : S₁ ≤ H := F₁.fixedField_le hd_cont hd_surj
  have hS₃H : S₃ ≤ H := (F₁.mul F₂).fixedField_le hd_cont hd_surj
  have hS₄H : S₄ ≤ H := Fc.fixedField_le hd_cont hd_surj
  have hI₁ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₁.toSubgroup :=
    F₁.lower_inertia_le_fixedField hd_cont hd_surj
  have hI₃ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₃.toSubgroup :=
    (F₁.mul F₂).lower_inertia_le_fixedField hd_cont hd_surj
  have hI₄ : unramifiedSubgroup D.degree.toMonoidHom L ≤ S₄.toSubgroup :=
    Fc.lower_inertia_le_fixedField hd_cont hd_surj
  let S := actualFrobeniusCommonStage D H L S₁ S₃ S₄ hLH
    hS₁H hS₃H hS₄H hI₁ hI₃ hI₄
  have hSH : S ≤ H := actualFrobeniusCommonStage_le_upper
    D H L S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H hI₁ hI₃ hI₄
  have hSI : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup :=
    actualFrobeniusCommonStage_contains_lowerInertia D H L
      S₁ S₃ S₄ hLH hS₁H hS₃H hS₄H hI₁ hI₃ hI₄
  have hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S :=
    actualFrobeniusCommonStage_normal D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄
  let W : OpenSubgroup G := S ⊓ L
  have hWS : W ≤ S := inf_le_left
  have hWL : W ≤ L := inf_le_right
  have hWH : W ≤ H := hWS.trans hSH
  have hWI : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup := by
    intro x hx
    exact ⟨hSI hx, hx.1⟩
  have hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W := by
    intro g hg x hx
    change g * x * g⁻¹ ∈ S.toSubgroup ⊓ L.toSubgroup
    refine ⟨hSN g hg x (hWS hx), ?_⟩
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g (hWL hx) hg
  have hW₁ : W ≤ S₁ := hWS.trans
    (actualFrobeniusCommonStage_le_first D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄)
  have hW₃ : W ≤ S₃ := hWS.trans
    (actualFrobeniusCommonStage_le_second D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄)
  have hW₄ : W ≤ S₄ := hWS.trans
    (actualFrobeniusCommonStage_le_third D H L S₁ S₃ S₄ hLH
      hS₁H hS₃H hS₄H hI₁ hI₃ hI₄)
  exact ⟨W, hWH, hWL, hWI, hWN, hW₁, hW₄, hW₃, trivial⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteCommonStageOrbitUnit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The actual selected primes have a common normal finite stage where
their alternating Frobenius orbit product is a normalized unit. -/
theorem DworkFiniteLift.exists_commonStage_orbitUnit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
      (hW₂ : W ≤ F₂.fixedField hd_cont hd_surj)
      (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj),
      v.normalizedHom hd_surj W
        (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          F₂.exponent
          (actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)) *
        actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          F₁.exponent
          (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) *
        (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          (F₁.exponent + F₂.exponent)
          (actualFixedInclusion W _ hW₃
            ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)))⁻¹) = 1 := by
  obtain ⟨W, hWH, hW₁, hW₂, hW₃, hIW, hnormal⟩ :=
    actual_dwork_three_primes_commonStage D H L hLH hd_cont hd_surj F₁ F₂
  refine ⟨W, hWH, hIW, hnormal, hW₁, hW₂, hW₃, ?_⟩
  have hI₁ : (F₁.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨F₁.fixedField_inertia_le_lower hd_cont hd_surj hsupport hx,
      hx.2⟩
  have hI₂ : (F₂.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨F₂.fixedField_inertia_le_lower hd_cont hd_surj hsupport hx,
      hx.2⟩
  have hI₃ : ((F₁.mul F₂).fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨(F₁.mul F₂).fixedField_inertia_le_lower
      hd_cont hd_surj hsupport hx, hx.2⟩
  have hp₁ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₁ hI₁ _).trans (F₁.chosenPrime_valuation hd_cont hd_surj v)
  have hp₂ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₂ hI₂ _).trans (F₂.chosenPrime_valuation hd_cont hd_surj v)
  have hp₃ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₃
        ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₃ hI₃ _).trans
      ((F₁.mul F₂).chosenPrime_valuation hd_cont hd_surj v)
  exact actual_commonStage_alternatingOrbit_unit D.degree.toMonoidHom
    hd_surj v H W hWH hnormal φ F₁.exponent F₂.exponent
    _ _ _ hp₁ hp₃ hp₂


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301LowerCommonStageOrbitUnit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Refine the common prime stage inside the lower field while preserving inertia. -/
theorem DworkFiniteLift.exists_lowerCommonStage_orbitUnit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
      (hW₂ : W ≤ F₂.fixedField hd_cont hd_surj)
      (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj),
      v.normalizedHom hd_surj W
        (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          F₂.exponent
          (actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)) *
        actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          F₁.exponent
          (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) *
        (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
          (F₁.exponent + F₂.exponent)
          (actualFixedInclusion W _ hW₃
            ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)))⁻¹) = 1 := by
  obtain ⟨S, hSH, hSI, hSN, hS₁, hS₂, hS₃, _⟩ :=
    F₁.exists_commonStage_orbitUnit F₂ hd_cont hd_surj hsupport v φ
  let W : OpenSubgroup G := S ⊓ L
  have hWS : W ≤ S := inf_le_left
  have hWL : W ≤ L := inf_le_right
  have hWH : W ≤ H := hWS.trans hSH
  have hWI : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup := by
    intro x hx
    exact ⟨hSI hx, hx.1⟩
  have hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W := by
    intro g hg x hx
    change g * x * g⁻¹ ∈ S.toSubgroup ⊓ L.toSubgroup
    refine ⟨hSN g hg x (hWS hx), ?_⟩
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g (hWL hx) hg
  have hW₁ : W ≤ F₁.fixedField hd_cont hd_surj := hWS.trans hS₁
  have hW₂ : W ≤ F₂.fixedField hd_cont hd_surj := hWS.trans hS₂
  have hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj := hWS.trans hS₃
  refine ⟨W, hWH, hWL, hWI, hWN, hW₁, hW₂, hW₃, ?_⟩
  have hI₁ : (F₁.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hWI ⟨F₁.fixedField_inertia_le_lower hd_cont hd_surj hsupport hx, hx.2⟩
  have hI₂ : (F₂.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hWI ⟨F₂.fixedField_inertia_le_lower hd_cont hd_surj hsupport hx, hx.2⟩
  have hI₃ : ((F₁.mul F₂).fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hWI ⟨(F₁.mul F₂).fixedField_inertia_le_lower
      hd_cont hd_surj hsupport hx, hx.2⟩
  have hp₁ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₁ hI₁ _).trans (F₁.chosenPrime_valuation hd_cont hd_surj v)
  have hp₂ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₂ hI₂ _).trans (F₂.chosenPrime_valuation hd_cont hd_surj v)
  have hp₃ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₃
        ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₃ hI₃ _).trans
      ((F₁.mul F₂).chosenPrime_valuation hd_cont hd_surj v)
  exact actual_commonStage_alternatingOrbit_unit D.degree.toMonoidHom
    hd_surj v H W hWH hWN φ F₁.exponent F₂.exponent
    _ _ _ hp₁ hp₃ hp₂


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CommonUnitToUnramifiedUnit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A normalized unit at a finite stage containing lower inertia gives
an actual unit in the lower maximal-unramified fixed group. -/
theorem actual_commonStageUnit_to_unramifiedUnit
    (d : G →* Multiplicative (ZP P)) (hd : Function.Surjective d)
    (v : BasePValuation (A := A) P d)
    (L W : OpenSubgroup G) (hWL : W ≤ L)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (u : Fixed (A := A) W)
    (hu : v.normalizedHom hd W u = 1) :
    IsUnramifiedUnit d v hd L
      (⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup d L)) := by
  exact ⟨W, hWL, hIW, u, rfl, hu⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301UnramifiedOrbitUnitWitness.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The three-prime alternating Frobenius orbit has an actual lower
unramified unit representative. -/
theorem DworkFiniteLift.exists_unramifiedOrbitUnit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) :
    ∃ u : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L),
      IsUnramifiedUnit D.degree.toMonoidHom v hd_surj L u := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, hW₁, hW₂, hW₃, hunit⟩ :=
    F₁.exists_lowerCommonStage_orbitUnit F₂ hd_cont hd_surj hsupport v φ
  let p₁ := actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
  let p₂ := actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)
  let p₃ := actualFixedInclusion W _ hW₃
    ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
  let w : Fixed (A := A) W :=
    actualPowerProduct (actualFixedAction H W hWH hnormal φ) F₂.exponent p₂ *
    actualPowerProduct (actualFixedAction H W hWH hnormal φ) F₁.exponent p₁ *
    (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
      (F₁.exponent + F₂.exponent) p₃)⁻¹
  let u : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L) :=
    ⟨(w : A), fun i => w.2 ⟨i.1, hIW i.2⟩⟩
  refine ⟨u, ?_⟩
  exact actual_commonStageUnit_to_unramifiedUnit D.degree.toMonoidHom
    hd_surj v L W hWL hIW w hunit


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteOrbitAsGroupOrbit.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]

/-- Coercing a finite fixed-field orbit product gives the literal action orbit. -/
theorem actualPowerProduct_fixedAction_coe
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ : H) (n : ℕ) (a : Fixed (A := A) W) :
    ((actualPowerProduct (actualFixedAction H W hWH hnormal φ) n a :
      Fixed (A := A) W) : A) =
      ∏ i ∈ Finset.range n, φ.1 ^ i • (a : A) := by
  have hiter (i : ℕ) :
      (((actualFixedAction H W hWH hnormal φ :
        Fixed (A := A) W → Fixed (A := A) W)^[i] a : Fixed (A := A) W) : A) =
        φ.1 ^ i • (a : A) := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        change φ.1 • (((actualFixedAction H W hWH hnormal φ :
          Fixed (A := A) W → Fixed (A := A) W)^[i] a : Fixed (A := A) W) : A) = _
        rw [ih, ← mul_smul, pow_succ]
        congr 1
        group
  unfold actualPowerProduct
  change ((fixedSubgroup G A W.toSubgroup).subtype
    (∏ i ∈ Finset.range n,
      (actualFixedAction H W hWH hnormal φ :
        Fixed (A := A) W → Fixed (A := A) W)^[i] a) : A) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact hiter i


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteUnitNormIdentity.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The concrete lower-stage alternating unit maps to the exact product
of the three selected-field prime norms. -/
theorem DworkFiniteLift.threePrimeNorm_unramifiedUnitWitness
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ u : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L),
      IsUnramifiedUnit D.degree.toMonoidHom v hd_surj L u ∧
      ((unramifiedNorm D.degree.toMonoidHom L H hLH u :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) *
          ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A))) := by
  let d := D.degree.toMonoidHom
  let F₃ := F₁.mul F₂
  obtain ⟨W, hWH, hWL, hIW, hnormal, hW₁, hW₂, hW₃, hunit⟩ :=
    F₁.exists_lowerCommonStage_orbitUnit F₂ hd_cont hd_surj hsupport v φ
  let a₁ : Fixed (A := A) W :=
    actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
  let a₂ : Fixed (A := A) W :=
    actualFixedInclusion W _ hW₂ (F₂.chosenPrime hd_cont hd_surj v)
  let a₃ : Fixed (A := A) W :=
    actualFixedInclusion W _ hW₃ (F₃.chosenPrime hd_cont hd_surj v)
  let w : Fixed (A := A) W :=
    actualPowerProduct (actualFixedAction H W hWH hnormal φ) F₂.exponent a₂ *
    actualPowerProduct (actualFixedAction H W hWH hnormal φ) F₁.exponent a₁ *
    (actualPowerProduct (actualFixedAction H W hWH hnormal φ)
      (F₁.exponent + F₂.exponent) a₃)⁻¹
  let u : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(w : A), fun i => w.2 ⟨i.1, hIW i.2⟩⟩
  refine ⟨u, actual_commonStageUnit_to_unramifiedUnit d
    hd_surj v L W hWL hIW w hunit, ?_⟩
  let p₁ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₁.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₁.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₁.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₂ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₂.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₂.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₂.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₃ : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₃.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₃.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₃.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  obtain ⟨orbit₁, h₁⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ F₁.exponent p₁
  obtain ⟨orbit₂, h₂⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ F₂.exponent p₂
  obtain ⟨orbit₃, h₃⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ (F₁.exponent + F₂.exponent) p₃
  have horbit (n : ℕ) (a : Fixed (A := A) W)
      (p : fixedSubgroup G A (unramifiedSubgroup d L))
      (ha : (a : A) = (p : A))
      (orbit : Fin n → fixedSubgroup G A (unramifiedSubgroup d L))
      (ho : ∀ i, (orbit i : A) = φ.1 ^ (i : ℕ) • (p : A)) :
      ((actualPowerProduct (actualFixedAction H W hWH hnormal φ) n a :
        Fixed (A := A) W) : A) = ((∏ i, orbit i) : A) := by
    rw [actualPowerProduct_fixedAction_coe]
    rw [← Fin.prod_univ_eq_prod_range
      (fun i : ℕ => φ.1 ^ i • (a : A)) n]
    apply Finset.prod_congr rfl
    intro i _
    rw [ha]
    exact (ho i).symm
  have h₁' := horbit F₁.exponent a₁ p₁ rfl orbit₁ h₁
  have h₂' := horbit F₂.exponent a₂ p₂ rfl orbit₂ h₂
  have h₃' := horbit (F₁.exponent + F₂.exponent) a₃ p₃ rfl orbit₃ h₃
  have hu : u = (∏ i, orbit₂ i) * (∏ i, orbit₁ i) *
      (∏ i, orbit₃ i)⁻¹ := by
    apply Subtype.ext
    change (w : A) = _
    dsimp [w]
    rw [h₂', h₁', h₃']
    change ((∏ i, (orbit₂ i : A)) * (∏ i, (orbit₁ i : A))) *
      (∏ i, (orbit₃ i : A))⁻¹ =
      ((fixedSubgroup G A (unramifiedSubgroup d L)).subtype
        ((∏ i, orbit₂ i) * (∏ i, orbit₁ i) *
          (∏ i, orbit₃ i)⁻¹) : A)
    rw [map_mul, map_mul, map_inv, map_prod, map_prod, map_prod]
    rfl
  rw [hu]
  have hnorm := actual_alternatingThreePrimeNorm d H L hLH φ
    F₁.exponent F₂.exponent p₁ p₃ p₂
    orbit₁ orbit₂ orbit₃ h₁ h₂ h₃
  change (((unramifiedNorm d L H hLH
    ((∏ i, orbit₂ i) * (∏ i, orbit₁ i) *
      (∏ i, orbit₃ i)⁻¹) : fixedSubgroup G A _) : A)) = _ at hnorm
  rw [hnorm]
  have hn₁ := F₁.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₂ := F₂.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₃ := F₃.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₃' :
      (((openNorm (F₃.fixedField hd_cont hd_surj) H
        (F₃.fixedField_le hd_cont hd_surj)
        (F₃.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)) =
      ∏ i ∈ Finset.range (F₁.exponent + F₂.exponent),
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₃ :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) := by
    simpa only [F₃, d, p₃, DworkFiniteLift.mul_exponent] using hn₃
  rw [← hn₂, ← hn₁, ← hn₃']
  ac_rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatedOrbitUnitEquation.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A concrete unramified unit with the three Frobenius correction factors
at a common finite stage containing lower inertia. -/
theorem DworkFiniteLift.exists_conjugatedOrbitUnitEquation
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (hW₁ : W ≤ F₁.fixedField hd_cont hd_surj)
      (hW₄ : W ≤ (F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj)
      (hW₃ : W ≤ (F₁.mul F₂).fixedField hd_cont hd_surj),
      ∃ p₄ : Fixed (A := A)
        ((F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj),
      v.normalizedHom hd_surj _ p₄ = Multiplicative.ofAdd (1 : ZP P) ∧
      openNorm _ H ((F₂.conjugate (φ ^ F₁.exponent)).fixedField_le hd_cont hd_surj)
        p₄ = openNorm _ H (F₂.fixedField_le hd_cont hd_surj)
          (F₂.chosenPrime hd_cont hd_surj v) ∧
      let φW := actualFixedAction H W hWH hnormal φ
      let τ₁ := F₁.actualRemainder φ
      let τ₄ := (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ
      let p₁ := actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
      let p₄W := actualFixedInclusion W _ hW₄ p₄
      let p₃ := actualFixedInclusion W _ hW₃
        ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)
      let u := actualPowerProduct φW F₂.exponent p₄W *
        actualPowerProduct φW F₁.exponent p₁ *
        (actualPowerProduct φW (F₁.exponent + F₂.exponent) p₃)⁻¹
      let c₄ := p₄W * p₃⁻¹
      let c₁ := p₁ * p₃⁻¹
      let c₃ := p₃ *
        (actualFixedAction H W hWH hnormal τ₁ p₃)⁻¹
      v.normalizedHom hd_surj W u = 1 ∧
      v.normalizedHom hd_surj W c₄ = 1 ∧
      v.normalizedHom hd_surj W c₁ = 1 ∧
      v.normalizedHom hd_surj W c₃ = 1 ∧
      φW u * u⁻¹ =
        (actualFixedAction H W hWH hnormal τ₄ c₄ * c₄⁻¹) *
        (actualFixedAction H W hWH hnormal τ₁ c₁ * c₁⁻¹) *
        (actualFixedAction H W hWH hnormal τ₄ c₃ * c₃⁻¹) := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, hW₁, hW₄, hW₃, _⟩ :=
    F₁.exists_conjugatedCommonOrbitStage F₂ hd_cont hd_surj φ
  obtain ⟨p₄, hp₄, hnorm₄⟩ :=
    F₂.exists_conjugate_prime_same_norm (φ ^ F₁.exponent)
      hd_cont hd_surj v
  have hI₁ : (F₁.fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨F₁.fixedField_inertia_le_lower hd_cont hd_surj hsupport hx, hx.2⟩
  have hI₄ : ((F₂.conjugate (φ ^ F₁.exponent)).fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨(F₂.conjugate (φ ^ F₁.exponent)).fixedField_inertia_le_lower
      hd_cont hd_surj hsupport hx, hx.2⟩
  have hI₃ : ((F₁.mul F₂).fixedField hd_cont hd_surj).toSubgroup ⊓
      D.degree.toMonoidHom.ker ≤ W.toSubgroup := by
    intro x hx
    exact hIW ⟨(F₁.mul F₂).fixedField_inertia_le_lower
      hd_cont hd_surj hsupport hx, hx.2⟩
  have hp₁ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₁ hI₁ _).trans (F₁.chosenPrime_valuation hd_cont hd_surj v)
  have hp₄W : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₄ p₄) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₄ hI₄ _).trans hp₄
  have hp₃ : v.normalizedHom hd_surj W
      (actualFixedInclusion W _ hW₃
        ((F₁.mul F₂).chosenPrime hd_cont hd_surj v)) =
      Multiplicative.ofAdd (1 : ZP P) :=
    (actual_normalizedHom_fixedInclusion_of_unramified hd_surj v W _
      hW₃ hI₃ _).trans
      ((F₁.mul F₂).chosenPrime_valuation hd_cont hd_surj v)
  refine ⟨W, hWH, hWL, hIW, hnormal, hW₁, hW₄, hW₃,
    p₄, hp₄, hnorm₄, ?_⟩
  exact F₁.actual_concreteThreeOrbitCorrection F₂ hd_cont hd_surj v
    W hWH hnormal φ hW₁ hW₄ hW₃ p₄ hp₁ hp₄W hp₃


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ArbitrarySelectedPrimeOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Any prime in the selected fixed field has the same full Frobenius
orbit formula after the required exponent is applied. -/
theorem DworkFiniteLift.arbitraryPrime_norm_fullFrobeniusOrbit
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) (F.fixedField hd_cont hd_surj)) :
    ((openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (p ^ ((F.exponent * D.residueDegree H.toSubgroup) /
        D.residueDegree (F.fixedField hd_cont hd_surj).toSubgroup)) :
      Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range F.exponent,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨p.1, fun j => p.2
              ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  let S := F.fixedField hd_cont hd_surj
  let n := (actualNormalizedDegreeImage D H S
    (F.fixedField_le hd_cont hd_surj)).index
  let z : A :=
    ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2
        ⟨j.1, F.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A)
  have hdiv : n ∣ F.exponent :=
    F.selectedField_orbitLength_dvd_exponent hd_cont hd_surj φ hφ
  have hperiod : φ.1 ^ n • z = z :=
    F.selectedPrime_inertiaNorm_period hd_cont hd_surj p φ
  have hnorm := F.selectedField_norm_orbit hd_cont hd_surj hsupport φ hφ p
  have hindex : n * D.residueDegree H.toSubgroup =
      D.residueDegree S.toSubgroup :=
    actualNormalizedDegreeImage_index_mul_residueDegree D H S
      (F.fixedField_le hd_cont hd_surj)
  have hpow : (F.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree S.toSubgroup = F.exponent / n :=
    actual_targetPrime_exponent_eq_repetition _ _ _ _ hdiv
      hindex.symm (Nat.pos_of_ne_zero (D.residueDegree_open_ne_zero S))
  rw [map_pow]
  change ((openNorm S H (F.fixedField_le hd_cont hd_surj) p :
    Fixed (A := A) H) : A) ^ _ = _
  rw [hnorm, hpow]
  exact (actual_smulOrbitProduct_repetition φ.1 z n
    F.exponent hdiv hperiod).symm


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatePrimeFullOrbitNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A transported conjugate prime has the full Frobenius orbit whose
value equals the original selected target norm. -/
theorem DworkFiniteLift.conjugatePrime_fullOrbitNorm
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F : DworkFiniteLift D H L hLH q)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ s : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) ((F.conjugate s).fixedField hd_cont hd_surj))
    (hnorm : openNorm _ H ((F.conjugate s).fixedField_le hd_cont hd_surj) p =
      openNorm _ H (F.fixedField_le hd_cont hd_surj)
        (F.chosenPrime hd_cont hd_surj v)) :
    ((openNorm (F.fixedField hd_cont hd_surj) H
      (F.fixedField_le hd_cont hd_surj)
      (F.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range F.exponent,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨p.1, fun j => p.2
              ⟨j.1, (F.conjugate s).lower_inertia_le_fixedField
                hd_cont hd_surj j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  let Fc := F.conjugate s
  let S := F.fixedField hd_cont hd_surj
  let T := Fc.fixedField hd_cont hd_surj
  have hdeg : D.residueDegree T.toSubgroup = D.residueDegree S.toSubgroup := by
    rw [show T = OrbitFunctor.conjugate G s.1 S from
      F.conjugate_fixedField s hd_cont hd_surj]
    exact actual_residueDegree_conjugate
      (d := D.degree.toMonoidHom) s.1 S
  have horbit := Fc.arbitraryPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport φ hφ p
  change ((openNorm T H (Fc.fixedField_le hd_cont hd_surj)
    (p ^ ((Fc.exponent * D.residueDegree H.toSubgroup) /
      D.residueDegree T.toSubgroup)) : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range Fc.exponent, φ.1 ^ i • _ at horbit
  have hleft : openNorm T H (Fc.fixedField_le hd_cont hd_surj)
      (p ^ ((Fc.exponent * D.residueDegree H.toSubgroup) /
        D.residueDegree T.toSubgroup)) =
      openNorm S H (F.fixedField_le hd_cont hd_surj)
        (F.targetPrime hd_cont hd_surj v) := by
    rw [map_pow, hnorm, F.targetPrime_openNorm_pow]
    simp only [Fc, DworkFiniteLift.conjugate_exponent, hdeg]
    rfl
  rw [hleft] at horbit
  simpa only [Fc, DworkFiniteLift.conjugate_exponent] using horbit


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301AlternatingUnramifiedNormGeneral.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- A literal alternating Frobenius orbit product in the lower unramified
fixed group has the corresponding product of upper inertia-norm orbits. -/
theorem actual_alternatingUnramifiedNorm_general
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (φ : H) (e₁ e₂ : ℕ)
    (p₁ p₃ p₄ : fixedSubgroup G A (unramifiedSubgroup d L))
    (u : fixedSubgroup G A (unramifiedSubgroup d L))
    (hu : (u : A) =
      (∏ i ∈ Finset.range e₂, φ.1 ^ i • (p₄ : A)) *
      (∏ i ∈ Finset.range e₁, φ.1 ^ i • (p₁ : A)) *
      (∏ i ∈ Finset.range (e₁ + e₂), φ.1 ^ i • (p₃ : A))⁻¹) :
    ((unramifiedNorm d L H hLH u :
      fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
      (∏ i ∈ Finset.range e₂,
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₄ :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A)) *
      (∏ i ∈ Finset.range e₁,
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₁ :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A)) *
      (∏ i ∈ Finset.range (e₁ + e₂),
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₃ :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A))⁻¹ := by
  obtain ⟨orbit₁, h₁⟩ := actual_exists_unramifiedOrbitFamily d H L hLH φ e₁ p₁
  obtain ⟨orbit₄, h₄⟩ := actual_exists_unramifiedOrbitFamily d H L hLH φ e₂ p₄
  obtain ⟨orbit₃, h₃⟩ := actual_exists_unramifiedOrbitFamily d H L hLH
    φ (e₁ + e₂) p₃
  have hprod (n : ℕ) (p : fixedSubgroup G A (unramifiedSubgroup d L))
      (orbit : Fin n → fixedSubgroup G A (unramifiedSubgroup d L))
      (horbit : ∀ i, (orbit i : A) = φ.1 ^ (i : ℕ) • (p : A)) :
      ((∏ i, orbit i) : A) =
        ∏ i ∈ Finset.range n, φ.1 ^ i • (p : A) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun i : ℕ => φ.1 ^ i • (p : A)) n]
    exact Finset.prod_congr rfl (fun i _ => horbit i)
  have hu' : u = (∏ i, orbit₄ i) * (∏ i, orbit₁ i) *
      (∏ i, orbit₃ i)⁻¹ := by
    apply Subtype.ext
    change (u : A) = _
    rw [hu]
    change _ = ((fixedSubgroup G A (unramifiedSubgroup d L)).subtype
      ((∏ i, orbit₄ i) * (∏ i, orbit₁ i) *
        (∏ i, orbit₃ i)⁻¹) : A)
    rw [map_mul, map_mul, map_inv, map_prod, map_prod, map_prod]
    change _ =
      ((∏ i, (orbit₄ i : A)) * (∏ i, (orbit₁ i : A))) *
        (∏ i, (orbit₃ i : A))⁻¹
    rw [hprod e₂ p₄ orbit₄ h₄,
      hprod e₁ p₁ orbit₁ h₁,
      hprod (e₁ + e₂) p₃ orbit₃ h₃]
  rw [hu']
  exact actual_alternatingThreePrimeNorm d H L hLH φ e₁ e₂
    p₁ p₃ p₄ orbit₁ orbit₄ orbit₃ h₁ h₄ h₃


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConjugatedConcreteNormEquation.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The conjugated finite orbit witness has exactly the desired three-prime
norm, while retaining its finite-stage Frobenius correction equation. -/
theorem DworkFiniteLift.exists_conjugatedNormEquation
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (u c₄ c₁ c₃ : Fixed (A := A) W),
      v.normalizedHom hd_surj W u = 1 ∧
      v.normalizedHom hd_surj W c₄ = 1 ∧
      v.normalizedHom hd_surj W c₁ = 1 ∧
      v.normalizedHom hd_surj W c₃ = 1 ∧
      (let τ₁ := F₁.actualRemainder φ
       let τ₄ := (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ
       actualFixedAction H W hWH hnormal φ u * u⁻¹ =
        (actualFixedAction H W hWH hnormal τ₄ c₄ * c₄⁻¹) *
        (actualFixedAction H W hWH hnormal τ₁ c₁ * c₁⁻¹) *
        (actualFixedAction H W hWH hnormal τ₄ c₃ * c₃⁻¹)) ∧
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩ :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) *
          ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A))) := by
  let d := D.degree.toMonoidHom
  let Fc := F₂.conjugate (φ ^ F₁.exponent)
  let F₃ := F₁.mul F₂
  obtain ⟨W, hWH, hWL, hIW, hnormal, hW₁, hW₄, hW₃,
    p₄, hp₄, hnorm₄, hu, hc₄, hc₁, hc₃, hstar⟩ :=
      F₁.exists_conjugatedOrbitUnitEquation F₂ hd_cont hd_surj
        hsupport v φ
  let p₁ : Fixed (A := A) W :=
    actualFixedInclusion W _ hW₁ (F₁.chosenPrime hd_cont hd_surj v)
  let p₄W : Fixed (A := A) W := actualFixedInclusion W _ hW₄ p₄
  let p₃ : Fixed (A := A) W :=
    actualFixedInclusion W _ hW₃ (F₃.chosenPrime hd_cont hd_surj v)
  let φW : Fixed (A := A) W →* Fixed (A := A) W :=
    actualFixedAction H W hWH hnormal φ
  let u : Fixed (A := A) W :=
    actualPowerProduct φW F₂.exponent p₄W *
    actualPowerProduct φW F₁.exponent p₁ *
    (actualPowerProduct φW (F₁.exponent + F₂.exponent) p₃)⁻¹
  let c₄ := p₄W * p₃⁻¹
  let c₁ := p₁ * p₃⁻¹
  let c₃ := p₃ * (actualFixedAction H W hWH hnormal
    (F₁.actualRemainder φ) p₃)⁻¹
  refine ⟨W, hWH, hWL, hIW, hnormal, u, c₄, c₁, c₃,
    hu, hc₄, hc₁, hc₃, hstar, ?_⟩
  let p₁U : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₁.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₁.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₁.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₄U : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨p₄.1, fun j => p₄.2
      ⟨j.1, Fc.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let p₃U : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(F₃.chosenPrime hd_cont hd_surj v).1, fun j =>
      (F₃.chosenPrime hd_cont hd_surj v).2
        ⟨j.1, F₃.lower_inertia_le_fixedField hd_cont hd_surj j.2⟩⟩
  let uU : fixedSubgroup G A (unramifiedSubgroup d L) :=
    ⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩
  have horbit : (uU : A) =
      (∏ i ∈ Finset.range F₂.exponent, φ.1 ^ i • (p₄U : A)) *
      (∏ i ∈ Finset.range F₁.exponent, φ.1 ^ i • (p₁U : A)) *
      (∏ i ∈ Finset.range (F₁.exponent + F₂.exponent),
        φ.1 ^ i • (p₃U : A))⁻¹ := by
    change (u : A) = _
    dsimp [u]
    rw [actualPowerProduct_fixedAction_coe,
      actualPowerProduct_fixedAction_coe,
      actualPowerProduct_fixedAction_coe]
    rfl
  have hnorm := actual_alternatingUnramifiedNorm_general d H L hLH φ
    F₁.exponent F₂.exponent p₁U p₃U p₄U uU horbit
  have hn₁ := F₁.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  have hn₄ := F₂.conjugatePrime_fullOrbitNorm
    hd_cont hd_surj hsupport v φ (φ ^ F₁.exponent) hφ p₄ hnorm₄
  have hn₃ := F₃.targetPrime_norm_fullFrobeniusOrbit
    hd_cont hd_surj hsupport v φ hφ
  change ((unramifiedNorm d L H hLH uU :
    fixedSubgroup G A (unramifiedSubgroup d H)) : A) = _
  rw [hnorm]
  have hn₃' :
      (((openNorm (F₃.fixedField hd_cont hd_surj) H
        (F₃.fixedField_le hd_cont hd_surj)
        (F₃.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)) =
      ∏ i ∈ Finset.range (F₁.exponent + F₂.exponent),
        φ.1 ^ i • ((unramifiedNorm d L H hLH p₃U :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) := by
    simpa only [F₃, d, p₃U, DworkFiniteLift.mul_exponent] using hn₃
  rw [← hn₄, ← hn₁, ← hn₃']
  ac_rfl


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ThreeCorrectionFinFamily.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Package the three concrete degree-zero correction terms as a finite
family for the cyclic unit-cohomology lift. -/
theorem actual_threeCorrection_finFamily
    (d : G →* Multiplicative (ZP P))
    (H W : OpenSubgroup G) (hWH : W ≤ H)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ τ₁ τ₄ : H)
    (hτ₁ : τ₁.1 ∈ unramifiedSubgroup d H)
    (hτ₄ : τ₄.1 ∈ unramifiedSubgroup d H)
    (u c₄ c₁ c₃ : Fixed (A := A) W)
    (v : BasePValuation (A := A) P d) (hd : Function.Surjective d)
    (hc₄ : v.normalizedHom hd W c₄ = 1)
    (hc₁ : v.normalizedHom hd W c₁ = 1)
    (hc₃ : v.normalizedHom hd W c₃ = 1)
    (heq : actualFixedAction H W hWH hnormal φ u * u⁻¹ =
      (actualFixedAction H W hWH hnormal τ₄ c₄ * c₄⁻¹) *
      (actualFixedAction H W hWH hnormal τ₁ c₁ * c₁⁻¹) *
      (actualFixedAction H W hWH hnormal τ₄ c₃ * c₃⁻¹)) :
    ∃ (τ : Fin 3 → H) (c : Fin 3 → Fixed (A := A) W),
      (∀ i, (τ i).1 ∈ unramifiedSubgroup d H) ∧
      (∀ i, v.normalizedHom hd W (c i) = 1) ∧
      actualFixedAction H W hWH hnormal φ u * u⁻¹ =
        ∏ i, actualFixedAction H W hWH hnormal (τ i) (c i) *
          (c i)⁻¹ := by
  refine ⟨![τ₄, τ₁, τ₄], ![c₄, c₁, c₃], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hτ₁, hτ₄]
  · intro i
    fin_cases i
    · exact hc₄
    · exact hc₁
    · exact hc₃
  · simpa [Fin.prod_univ_succ, mul_assoc] using heq


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteFinCorrectionWitness.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The actual three-prime ratio has a lower unramified unit witness with
the finite degree-zero correction family required by norm descent. -/
theorem DworkFiniteLift.exists_conjugatedNormFinCorrection
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (u : Fixed (A := A) W) (τ : Fin 3 → H)
      (c : Fin 3 → Fixed (A := A) W),
      v.normalizedHom hd_surj W u = 1 ∧
      (∀ i, v.normalizedHom hd_surj W (c i) = 1) ∧
      (∀ i, (τ i).1 ∈ unramifiedSubgroup D.degree.toMonoidHom H) ∧
      actualFixedAction H W hWH hnormal φ u * u⁻¹ =
        (∏ i, actualFixedAction H W hWH hnormal (τ i) (c i) *
          (c i)⁻¹) ∧
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩ :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
          fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) *
          ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A))) := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, u, c₄, c₁, c₃,
    hu, hc₄, hc₁, hc₃, hstar, hnorm⟩ :=
      F₁.exists_conjugatedNormEquation F₂ hd_cont hd_surj
        hsupport v φ hφ
  have hτ₁ : (F₁.actualRemainder φ).1 ∈
      unramifiedSubgroup D.degree.toMonoidHom H :=
    F₁.actualRemainder_in_inertia φ hφ
  have hτ₄ : ((F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ).1 ∈
      unramifiedSubgroup D.degree.toMonoidHom H :=
    (F₂.conjugate (φ ^ F₁.exponent)).actualRemainder_in_inertia φ hφ
  obtain ⟨τ, c, hτ, hc, heq⟩ := actual_threeCorrection_finFamily
    D.degree.toMonoidHom H W hWH hnormal φ
    (F₁.actualRemainder φ)
    ((F₂.conjugate (φ ^ F₁.exponent)).actualRemainder φ)
    hτ₁ hτ₄ u c₄ c₁ c₃ v hd_surj hc₄ hc₁ hc₃ hstar
  exact ⟨W, hWH, hWL, hIW, hnormal, u, τ, c,
    hu, hc, hτ, heq, hnorm⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301NormFixedFromCorrection.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- An inertia-coboundary correction equation makes the genuine
lower-to-upper unramified norm fixed by arithmetic Frobenius. -/
theorem actual_unramifiedNorm_fixed_of_correctionEquation
    (d : G →* Multiplicative (ZP P))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (W : OpenSubgroup G) (hWH : W ≤ H)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (φ : H) (u : Fixed (A := A) W)
    (τ : Fin 3 → H) (c : Fin 3 → Fixed (A := A) W)
    (hτ : ∀ i, (τ i).1 ∈ unramifiedSubgroup d H)
    (heq : actualFixedAction H W hWH hnormal φ u * u⁻¹ =
      ∏ i, actualFixedAction H W hWH hnormal (τ i) (c i) *
        (c i)⁻¹) :
    let uU : fixedSubgroup G A (unramifiedSubgroup d L) :=
      ⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩
    let Nu := unramifiedNorm d L H hLH uU
    φ.1 • (Nu : A) = (Nu : A) := by
  dsimp only
  let E := unramifiedSubgroup d L
  let I := unramifiedSubgroup d H
  let uU : fixedSubgroup G A E :=
    ⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩
  let cU (i : Fin 3) : fixedSubgroup G A E :=
    ⟨(c i : A), fun j => (c i).2 ⟨j.1, hIW j.2⟩⟩
  let N : fixedSubgroup G A E →* fixedSubgroup G A I :=
    unramifiedNorm d L H hLH
  have hnormalL : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
    intro g hg x hx
    exact (Subgroup.normal_subgroupOf_iff hLH).mp hN x g hx hg
  have hact (g : H) (a : Fixed (A := A) W) :
      ((N (⟨((actualFixedAction H W hWH hnormal g a :
        Fixed (A := A) W) : A), fun j =>
        (actualFixedAction H W hWH hnormal g a).2
          ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
        fixedSubgroup G A I) : A) =
      g.1 • ((N (⟨(a : A), fun j => a.2 ⟨j.1, hIW j.2⟩⟩ :
        fixedSubgroup G A E) : fixedSubgroup G A I) : A) := by
    obtain ⟨a', ha', hNa'⟩ := actual_unramifiedNorm_equivariant
      d H L hLH g
      (⟨(a : A), fun j => a.2 ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E)
    have heq' : a' =
      (⟨((actualFixedAction H W hWH hnormal g a : Fixed (A := A) W) : A),
        fun j => (actualFixedAction H W hWH hnormal g a).2
          ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) := by
      apply Subtype.ext
      simpa only [actualFixedAction_coe] using ha'
    rw [heq'] at hNa'
    exact hNa'
  have hNormEq := congrArg N
    (show (⟨((actualFixedAction H W hWH hnormal φ u :
      Fixed (A := A) W) : A), fun j =>
      (actualFixedAction H W hWH hnormal φ u).2
        ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) * uU⁻¹ =
      ∏ i, (⟨((actualFixedAction H W hWH hnormal (τ i) (c i) :
        Fixed (A := A) W) : A), fun j =>
        (actualFixedAction H W hWH hnormal (τ i) (c i)).2
          ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) *
          (cU i)⁻¹ by
        apply Subtype.ext
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_prod] using
          congrArg Subtype.val heq)
  rw [map_mul, map_inv, map_prod] at hNormEq
  have hτfix (i : Fin 3) :
      ((N (⟨((actualFixedAction H W hWH hnormal (τ i) (c i) :
        Fixed (A := A) W) : A), fun j =>
          (actualFixedAction H W hWH hnormal (τ i) (c i)).2
            ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
          fixedSubgroup G A I) : A) = (N (cU i) : A) := by
    rw [hact]
    exact (N (cU i)).2 ⟨(τ i).1, hτ i⟩
  have hNormEqA :
      ((N (⟨((actualFixedAction H W hWH hnormal φ u :
        Fixed (A := A) W) : A), fun j =>
          (actualFixedAction H W hWH hnormal φ u).2
            ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
        fixedSubgroup G A I) : A) * (N uU : A)⁻¹ =
      ∏ i, ((N (⟨((actualFixedAction H W hWH hnormal (τ i) (c i) :
        Fixed (A := A) W) : A), fun j =>
          (actualFixedAction H W hWH hnormal (τ i) (c i)).2
            ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
        fixedSubgroup G A I) : A) * (N (cU i) : A)⁻¹ := by
    have h := congrArg (fixedSubgroup G A I).subtype hNormEq
    simpa only [map_mul, map_inv, map_prod] using h
  apply mul_right_cancel (b := ((N uU : fixedSubgroup G A I) : A)⁻¹)
  calc
    φ.1 • (N uU : A) * (N uU : A)⁻¹ =
      ((N (⟨((actualFixedAction H W hWH hnormal φ u :
        Fixed (A := A) W) : A), fun j =>
        (actualFixedAction H W hWH hnormal φ u).2
          ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
          fixedSubgroup G A I) : A) * (N uU : A)⁻¹ := by rw [hact]
    _ = ∏ i, ((N (⟨((actualFixedAction H W hWH hnormal (τ i) (c i) :
        Fixed (A := A) W) : A), fun j =>
          (actualFixedAction H W hWH hnormal (τ i) (c i)).2
            ⟨j.1, hIW j.2⟩⟩ : fixedSubgroup G A E) :
          fixedSubgroup G A I) : A) * (N (cU i) : A)⁻¹ := by
          exact hNormEqA
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [hτfix i, mul_inv_cancel]
    _ = (N uU : A) * (N uU : A)⁻¹ := by simp


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0300FiniteDworkNormClassEquality.lean. -/
section

namespace LeanNTBench.ClassField

noncomputable section

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The finite norm is invariant under the action of an element of the upper
group when the lower subgroup is normal. This is the finite coset calculation
used in the Dwork norm comparison. -/
theorem dwork_relativeNorm_action
    (H L : Subgroup G) (hLH : L ≤ H) [hL : (L.subgroupOf H).Normal]
    [Finite (H ⧸ L.subgroupOf H)] (s : H)
    (a : fixedSubgroup G A L) :
    relativeNorm G A H L hLH
        (⟨(s : G) • a.val, by
          intro l
          have hc : s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H :=
            by simpa only [inv_inv] using
              hL.conj_mem ⟨(l : G), hLH l.property⟩ l.property s⁻¹
          let l' : L := ⟨((s⁻¹ * ⟨(l : G), hLH l.property⟩ * s : H) : G), by
            change s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H
            exact hc⟩
          calc
            (l : G) • ((s : G) • a.val) = ((l : G) * (s : G)) • a.val := by
              rw [mul_smul]
            _ = ((s : G) * (l' : G)) • a.val := by
              congr 1
              simp [l', mul_assoc]
            _ = (s : G) • a.val := by rw [mul_smul, a.property l']⟩ :
          fixedSubgroup G A L) = relativeNorm G A H L hLH a := by
  apply Subtype.ext
  letI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  let e : (H ⧸ L.subgroupOf H) ≃ (H ⧸ L.subgroupOf H) :=
    Equiv.mulRight (QuotientGroup.mk s)
  have ht (q : H ⧸ L.subgroupOf H) :
      cosetAction G A H L hLH
          (⟨(s : G) • a.val, by
            intro l
            have hc : s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H :=
              by simpa only [inv_inv] using
                hL.conj_mem ⟨(l : G), hLH l.property⟩ l.property s⁻¹
            let l' : L := ⟨((s⁻¹ * ⟨(l : G), hLH l.property⟩ * s : H) : G), by
              change s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H
              exact hc⟩
            calc
              (l : G) • ((s : G) • a.val) = ((l : G) * (s : G)) • a.val := by
                rw [mul_smul]
              _ = ((s : G) * (l' : G)) • a.val := by
                congr 1
                simp [l', mul_assoc]
              _ = (s : G) • a.val := by rw [mul_smul, a.property l']⟩ :
            fixedSubgroup G A L) q = cosetAction G A H L hLH a (e q) := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change (x : G) • ((s : G) • a.val) = ((x : G) * (s : G)) • a.val
      rw [mul_smul]
  change normValue G A H L hLH _ = normValue G A H L hLH a
  unfold normValue
  simp_rw [ht]
  exact e.prod_comp (cosetAction G A H L hLH a)

/-- The finite norm of an action coboundary is one. -/
theorem dwork_relativeNorm_coboundary
    (H L : Subgroup G) (hLH : L ≤ H) [hL : (L.subgroupOf H).Normal]
    [Finite (H ⧸ L.subgroupOf H)] (s : H)
    (a b : fixedSubgroup G A L)
    (hb : (b : A) = (s : G) • (a : A) * (a : A)⁻¹) :
    relativeNorm G A H L hLH b = 1 := by
  let sa : fixedSubgroup G A L :=
    ⟨(s : G) • a.val, by
      intro l
      have hc : s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H := by
        simpa only [inv_inv] using
          hL.conj_mem ⟨(l : G), hLH l.property⟩ l.property s⁻¹
      let l' : L := ⟨((s⁻¹ * ⟨(l : G), hLH l.property⟩ * s : H) : G), by
        change s⁻¹ * ⟨(l : G), hLH l.property⟩ * s ∈ L.subgroupOf H
        exact hc⟩
      calc
        (l : G) • ((s : G) • a.val) = ((l : G) * (s : G)) • a.val := by
          rw [mul_smul]
        _ = ((s : G) * (l' : G)) • a.val := by
          congr 1
          simp [l', mul_assoc]
        _ = (s : G) • a.val := by rw [mul_smul, a.property l']⟩
  have hb' : b = sa * a⁻¹ := Subtype.ext hb
  rw [hb', map_mul, map_inv]
  have hs : relativeNorm G A H L hLH sa =
      relativeNorm G A H L hLH a :=
    dwork_relativeNorm_action H L hLH s a
  rw [hs, mul_inv_cancel]

end
end LeanNTBench.ClassField


end

/- Inlined from .workspace/tmp/NT0300ActualDworkDescentFiniteClass.lean. -/
section

namespace LeanNTBench.ClassField

noncomputable section

variable {G D : Type*} [Group G] [CommGroup D]

/-- Total ramification gives an inertia representative of every coset of L in H. -/
theorem dwork_inertia_representative
    (d : G →* D) (H L : Subgroup G) (hLH : L ≤ H)
    (hTot : L.map d = H.map d) (h : H) :
    ∃ (i : (H ⊓ d.ker : Subgroup G)), (i : G) * (h : G)⁻¹ ∈ L := by
  have hdmem : d (h : G) ∈ L.map d := by
    rw [hTot]
    exact Subgroup.mem_map_of_mem d h.property
  obtain ⟨l, hl, hdl⟩ := Subgroup.mem_map.mp hdmem
  let i : (H ⊓ d.ker : Subgroup G) := ⟨l⁻¹ * (h : G),
    ⟨H.mul_mem (H.inv_mem (hLH hl)) h.property, by
      change d (l⁻¹ * (h : G)) = 1
      rw [map_mul, map_inv, ← hdl, inv_mul_cancel]⟩⟩
  refine ⟨i, ?_⟩
  change l⁻¹ * (h : G) * (h : G)⁻¹ ∈ L
  simpa only [mul_inv_cancel_right] using L.inv_mem hl

/-- The inertia subgroup of L is normal in H when L/H is normal. -/
theorem dwork_inertia_normal
    (d : G →* D) (H L : Subgroup G) (hLH : L ≤ H)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) :
    (L ⊓ d.ker).subgroupOf H |>.Normal := by
  apply (Subgroup.normal_subgroupOf_iff
    (inf_le_left.trans hLH : L ⊓ d.ker ≤ H)).mpr
  intro x g hx hg
  refine ⟨hnorm g hg x hx.1, ?_⟩
  change d (g * x * g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hx.2]
  simp

/-- Under total ramification, inertia maps onto the finite quotient H/L. -/
theorem dwork_inertia_quotient_surjective
    (d : G →* D) (H L : Subgroup G) (hLH : L ≤ H)
    (hTot : L.map d = H.map d)
    [hN : (L.subgroupOf H).Normal] :
    Function.Surjective
      ((QuotientGroup.mk' (L.subgroupOf H)).comp
        (Subgroup.inclusion (inf_le_left : H ⊓ d.ker ≤ H))) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ h =>
    obtain ⟨i, hi⟩ := dwork_inertia_representative d H L hLH hTot h
    refine ⟨i, ?_⟩
    apply QuotientGroup.eq.mpr
    change (i : G)⁻¹ * (h : G) ∈ L
    have hNormal := (Subgroup.normal_subgroupOf_iff hLH).mp hN
    have hi' := hNormal ((i : G) * (h : G)⁻¹) (h : G)⁻¹ hi
      (H.inv_mem h.property)
    have hii : (h : G)⁻¹ * (i : G) ∈ L := by
      convert hi' using 1; group
    convert L.inv_mem hii using 1; group


/-- The quotient H/I_L is abelian under the abelian L/H hypothesis. -/
theorem dwork_inertia_quotient_commutator
    (d : G →* D) (H L : Subgroup G)
    (hab : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ L)
    (a b : H) :
    (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ L ⊓ d.ker := by
  refine ⟨hab a a.property b b.property, ?_⟩
  change d ((a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹) = 1
  simp only [map_mul, map_inv]
  simp

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The chosen positive Frobenius lift and the given σ have the same action
on an L-fixed prime, because their quotient lies in L. -/
theorem dwork_lift_action_prime
    (H L : Subgroup G)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (s st : H) (hpre : (st : G) * (s : G)⁻¹ ∈ L)
    (π : fixedSubgroup G A L) :
    (st : G) • (π : A) = (s : G) • (π : A) := by
  have hss : (s : G)⁻¹ * (st : G) ∈ L := by
    have hconj := hnorm (s : G)⁻¹ (H.inv_mem s.property)
      ((st : G) * (s : G)⁻¹) hpre
    convert hconj using 1; group
  have hfix := π.property ⟨(s : G)⁻¹ * (st : G), hss⟩
  calc
    (st : G) • (π : A) =
        (s : G) • (((s : G)⁻¹ * (st : G)) • (π : A)) := by
          rw [← mul_smul]
          congr 1
          group
    _ = (s : G) • (π : A) := by rw [hfix]

/-- Rewrite the supplied Dwork equation with the actual chosen Frobenius lift. -/
theorem dwork_relation_with_lift
    (H L : Subgroup G)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (s st : H) (hpre : (st : G) * (s : G)⁻¹ ∈ L)
    (frob : G) (y : A) (π : fixedSubgroup G A L)
    (hrel : frob • y * y⁻¹ = (s : G) • (π : A) * (π : A)⁻¹) :
    frob • y * y⁻¹ = (st : G) • (π : A) * (π : A)⁻¹ := by
  rw [dwork_lift_action_prime H L hnorm s st hpre π]
  exact hrel

/-- The prime of the Frobenius fixed field is fixed by the chosen lift. -/
theorem dwork_fixed_prime_lift
    (S : Subgroup G) (st : G) (hst : st ∈ S)
    (πS : fixedSubgroup G A S) :
    st • (πS : A) = (πS : A) :=
  πS.property ⟨st, hst⟩

/-- Total ramification replaces the action of any element of `H` on an
`L`-fixed element by the action of an inertia element. -/
theorem dwork_inertia_action
    {D : Type*} [CommGroup D] (d : G →* D)
    (H L : Subgroup G) (hLH : L ≤ H)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hTot : L.map d = H.map d)
    (s : H) (a : fixedSubgroup G A L) :
    ∃ i : (H ⊓ d.ker : Subgroup G),
      (i : G) • (a : A) = (s : G) • (a : A) := by
  obtain ⟨i, hi⟩ := dwork_inertia_representative d H L hLH hTot s
  have his : (s : G)⁻¹ * (i : G) ∈ L := by
    have hc := hnorm (s : G)⁻¹ (H.inv_mem s.property)
      ((i : G) * (s : G)⁻¹) hi
    convert hc using 1; group
  refine ⟨i, ?_⟩
  have hfix := a.property ⟨(s : G)⁻¹ * (i : G), his⟩
  calc
    (i : G) • (a : A) =
        (s : G) • (((s : G)⁻¹ * (i : G)) • (a : A)) := by
          rw [← mul_smul]
          congr 1
          group
    _ = (s : G) • (a : A) := by rw [hfix]

/-- Under total ramification, the finite inertia norm kills the
`s - 1` coboundary of an `L`-fixed element. -/
theorem dwork_inertiaNorm_coboundary
    {D : Type*} [CommGroup D] (d : G →* D)
    (H L : Subgroup G) (hLH : L ≤ H)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hTot : L.map d = H.map d)
    [Finite (((H ⊓ d.ker : Subgroup G)) ⧸
      ((L ⊓ d.ker).subgroupOf (H ⊓ d.ker)))]
    (s : H) (a : fixedSubgroup G A L)
    (b : fixedSubgroup G A (L ⊓ d.ker))
    (hb : (b : A) = (s : G) • (a : A) * (a : A)⁻¹) :
    relativeNorm G A (H ⊓ d.ker) (L ⊓ d.ker)
      (inf_le_inf_right _ hLH) b = 1 := by
  obtain ⟨i, hi⟩ := dwork_inertia_action d H L hLH hnorm hTot s a
  let aI : fixedSubgroup G A (L ⊓ d.ker) :=
    ⟨a, fun l => a.property ⟨l, l.property.1⟩⟩
  letI : ((L ⊓ d.ker).subgroupOf (H ⊓ d.ker)).Normal := by
    apply (Subgroup.normal_subgroupOf_iff (inf_le_inf_right _ hLH)).mpr
    intro x g hx hg
    refine ⟨hnorm g hg.1 x hx.1, ?_⟩
    change d (g * x * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx.2]
    simp
  apply dwork_relativeNorm_coboundary (H ⊓ d.ker) (L ⊓ d.ker)
    (inf_le_inf_right _ hLH) i aI b
  simpa only [aI, Subtype.coe_mk, ← hi] using hb

end LeanNTBench.ClassField


namespace LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Total ramification kills the actual unramified norm of the prime
coboundary appearing in Dwork's relation. -/
theorem dwork_openPrime_coboundary_unramifiedNorm_one
    (d : G →* Multiplicative (ZP Set.univ))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (htotram : L.toSubgroup.map d = H.toSubgroup.map d)
    (π : Fixed (A := A) L) (s : H)
    (b : fixedSubgroup G A (unramifiedSubgroup d L))
    (hb : (b : A) = (s : G) • (π : A) * (π : A)⁻¹) :
    unramifiedNorm (A := A) d L H hLH b = 1 := by
  letI : Finite (((H.toSubgroup ⊓ d.ker : Subgroup G)) ⧸
      ((L.toSubgroup ⊓ d.ker).subgroupOf (H.toSubgroup ⊓ d.ker))) :=
    unramified_quotient_finite d L H
  exact dwork_inertiaNorm_coboundary d H.toSubgroup L.toSubgroup hLH
    hnorm htotram s π b hb

end LeanNTBench.ClassField


end

/- Inlined from .workspace/tmp/NT0301ArbitraryPFrobeniusGeneration.lean. -/
section

namespace LeanNTBench.ClassField

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
variable {P : Set Nat.Primes}

theorem dwork_degree_one_inertia_generation_arbitraryP
    (d : K →* Multiplicative (ZP P))
    (hdcont : Continuous d) (hdsurj : Function.Surjective d)
    (frob : K) (hfrob : d frob = Multiplicative.ofAdd (1 : ZP P)) :
    closure ((Subgroup.zpowers frob ⊔ d.ker : Subgroup K) : Set K) = Set.univ := by
  have hdense : closure (Set.range (fun k : ℤ => d (frob ^ k))) = Set.univ := by
    have hnat : closure (Set.range (fun n : ℕ => d (frob ^ n))) = Set.univ := by
      have hfun : (fun n : ℕ => d (frob ^ n)) =
          (fun n : ℕ => Multiplicative.ofAdd (n : ZP P)) := by
        funext n
        rw [map_pow, hfrob]
        apply Multiplicative.ext
        simp [nsmul_eq_mul]
      rw [hfun]
      exact (Neukirch_ANT_IV_5_Ex2.Parameterized.zp_nat_diagonal_dense P).closure_range
    apply Set.eq_univ_of_univ_subset
    calc
      Set.univ = closure (Set.range (fun n : ℕ => d (frob ^ n))) := hnat.symm
      _ ⊆ closure (Set.range (fun k : ℤ => d (frob ^ k))) := by
        apply closure_mono
        rintro _ ⟨n, rfl⟩
        exact ⟨(n : ℤ), by simp⟩
  have hpre : d ⁻¹' Set.range (fun k : ℤ => d (frob ^ k)) ⊆
      ((Subgroup.zpowers frob ⊔ d.ker : Subgroup K) : Set K) := by
    rintro x ⟨k, hk⟩
    have hxker : x * (frob ^ k)⁻¹ ∈ d.ker := by
      change d (x * (frob ^ k)⁻¹) = 1
      rw [map_mul, map_inv, ← hk, mul_inv_cancel]
    have hmul := (Subgroup.zpowers frob ⊔ d.ker).mul_mem
      ((le_sup_right : d.ker ≤ Subgroup.zpowers frob ⊔ d.ker) hxker)
      ((le_sup_left : Subgroup.zpowers frob ≤ Subgroup.zpowers frob ⊔ d.ker)
        (Subgroup.zpow_mem (Subgroup.zpowers frob)
        (Subgroup.mem_zpowers frob) k))
    convert hmul using 1
    group
  apply Set.eq_univ_of_univ_subset
  intro x _
  have hopen := Neukirch_ANT_IV_5_Ex2.Parameterized.zp_degree_isOpenMap
    d hdcont hdsurj
  have hx : x ∈ closure (d ⁻¹' Set.range (fun k : ℤ => d (frob ^ k))) :=
    hopen.preimage_closure_subset_closure_preimage (by rw [hdense]; trivial)
  exact closure_mono hpre hx

theorem dwork_fixed_of_degree_one_frobenius_arbitraryP
    {A : Type*} [CommGroup A] [MulDistribMulAction K A]
    (d : K →* Multiplicative (ZP P))
    (hdcont : Continuous d) (hdsurj : Function.Surjective d)
    (hmodule : IsDiscreteModule (G := K) (A := A))
    (frob : K) (hfrob : d frob = Multiplicative.ofAdd (1 : ZP P))
    (a : A) (hI : ∀ i : d.ker, (i : K) • a = a)
    (hfa : frob • a = a) :
    ∀ k : K, k • a = a := by
  let T : Subgroup K := MulAction.stabilizer K a
  have hTclosed : IsClosed (T : Set K) :=
    (MulAction.stabilizer K a).isClosed_of_isOpen (hmodule a)
  have hk : d.ker ≤ T := by
    intro k hk
    exact hI ⟨k, hk⟩
  have hgen : (Subgroup.zpowers frob ⊔ d.ker : Subgroup K) ≤ T :=
    sup_le (Subgroup.zpowers_le.mpr hfa) hk
  have hdense := dwork_degree_one_inertia_generation_arbitraryP
    d hdcont hdsurj frob hfrob
  intro k
  exact hTclosed.closure_subset_iff.mpr hgen (by rw [hdense]; trivial)

theorem dwork_fixed_of_actual_normalized_frobenius_arbitraryP
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommGroup A] [MulDistribMulAction G A]
    (d : G →* Multiplicative (ZP P))
    (hdcont : Continuous d) (hdsurj : Function.Surjective d)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (L : OpenSubgroup G) (frob : L)
    (hfrob : d frob = Multiplicative.ofAdd
      (residueDegree d L : ZP P)) (a : A)
    (hI : ∀ i : unramifiedSubgroup d L, (i : G) • a = a)
    (hfa : (frob : G) • a = a) :
    ∀ l : L, (l : G) • a = a := by
  let D := Neukirch_ANT_IV_5_Ex2.Parameterized.zpDegreeData
    P d hdcont hdsurj
  have hf : D.normalizedDegree L frob =
      Multiplicative.ofAdd (1 : ZP P) := by
    apply Multiplicative.ext
    apply Neukirch_ANT_IV_5_Ex2.Parameterized.zpMulNat_injective
      P (D.residueDegree_open_ne_zero L)
    change D.residueDegree L.toSubgroup •
      (D.normalizedDegree L frob).toAdd =
      D.residueDegree L.toSubgroup • (1 : ZP P)
    rw [D.residueDegree_nsmul_normalizedDegree L]
    change (d frob).toAdd =
      residueDegree d L • (1 : ZP P)
    rw [hfrob]
    simp [nsmul_eq_mul]
  letI : CompactSpace L := isCompact_iff_compactSpace.mp L.isClosed.isCompact
  have hmoduleL : IsDiscreteModule (G := L) (A := A) := by
    intro x
    exact (hmodule x).preimage continuous_subtype_val
  apply dwork_fixed_of_degree_one_frobenius_arbitraryP
    (D.normalizedDegree L).toMonoidHom
    (D.normalizedDegree L).continuous_toFun
    (D.normalizedDegree_surjective L) hmoduleL frob hf a
  · intro i
    have hi : i.1 ∈ (D.normalizedDegree L).toMonoidHom.ker := i.2
    have hi' : d i.1.1 = 1 := by
      simpa only [D.normalizedDegree_ker L] using hi
    exact hI ⟨i.1.1, i.1.2, hi'⟩
  · exact hfa

/-- The finite maximal-unramified norm descends to the upper field once it
is invariant under the lower normalized Frobenius. -/
theorem dwork_unramifiedNorm_fixed_base_of_frobenius_arbitraryP
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommGroup A] [MulDistribMulAction G A]
    (d : G →* Multiplicative (ZP P))
    (hdcont : Continuous d) (hdsurj : Function.Surjective d)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hnorm : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (htotram : L.toSubgroup.map d = H.toSubgroup.map d)
    (frob : L)
    (hfrob : d frob = Multiplicative.ofAdd
      (residueDegree d L : ZP P))
    (y : fixedSubgroup G A (unramifiedSubgroup d L))
    (hfy : (frob : G) •
        (unramifiedNorm (A := A) d L H hLH y : A) =
      (unramifiedNorm (A := A) d L H hLH y : A)) :
    ∃ z : Fixed (A := A) H,
      (z : A) = (unramifiedNorm (A := A) d L H hLH y : A) := by
  let z := (unramifiedNorm (A := A) d L H hLH y : A)
  have hzI : ∀ i : unramifiedSubgroup d L, (i : G) • z = z := by
    intro i
    exact (unramifiedNorm (A := A) d L H hLH y).property
      ⟨i, unramifiedSubgroup_mono d hLH i.property⟩
  have hzL : ∀ l : L, (l : G) • z = z :=
    dwork_fixed_of_actual_normalized_frobenius_arbitraryP
      d hdcont hdsurj hmodule L frob hfrob z hzI hfy
  let zL : Fixed (A := A) L := ⟨z, hzL⟩
  refine ⟨⟨z, ?_⟩, rfl⟩
  intro h
  obtain ⟨i, hi⟩ := dwork_inertia_action d H.toSubgroup L.toSubgroup
    hLH hnorm htotram h zL
  change (h : G) • z = z
  rw [← hi]
  exact (unramifiedNorm (A := A) d L H hLH y).property i

end LeanNTBench.ClassField


end

/- Inlined from .workspace/tmp/NT0301NormalizedFrobeniusFixedUpper.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- An upper-inertia fixed element invariant under a normalized degree-one
Frobenius is fixed by the whole upper open subgroup. -/
theorem actual_fixedUpper_of_normalizedFrobenius
    (D : DegreeData G (ZP P))
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (H : OpenSubgroup G) (φ : H)
    (hφ : D.normalizedDegree H φ = Multiplicative.ofAdd (1 : ZP P))
    (a : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H))
    (hfix : φ.1 • (a : A) = (a : A)) :
    ∃ b : Fixed (A := A) H, (b : A) = (a : A) := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  have hmoduleH : IsDiscreteModule (G := H) (A := A) := by
    intro x
    exact (hmodule x).preimage continuous_subtype_val
  let dH := (D.normalizedDegree H).toMonoidHom
  have hdH : Continuous dH := (D.normalizedDegree H).continuous_toFun
  have hsH : Function.Surjective dH := D.normalizedDegree_surjective H
  have hI : ∀ i : dH.ker, (i : H) • (a : A) = (a : A) := by
    intro i
    have hi : i.1.1 ∈ D.inertia := by
      have hi' : i.1 ∈ (D.inertia).subgroupOf H.toSubgroup := by
        rw [← D.normalizedDegree_ker H]
        exact i.2
      exact hi'
    change (i.1.1 : G) • (a : A) = (a : A)
    exact a.2 ⟨i.1.1, ⟨i.1.2, hi⟩⟩
  have hfixed := dwork_fixed_of_degree_one_frobenius_arbitraryP
    dH hdH hsH hmoduleH φ hφ (a : A) hI hfix
  exact ⟨⟨(a : A), hfixed⟩, rfl⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteNormFixedUpper.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The concrete corrected unramified norm is represented by a genuine
upper-field unit, and its value is the target-prime ratio. -/
theorem DworkFiniteLift.exists_conjugatedNorm_fixedUpper
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (u : Fixed (A := A) W),
      v.normalizedHom hd_surj W u = 1 ∧
      ∃ z : Fixed (A := A) H,
        (z : A) =
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) ∧
        (z : A) =
          (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
            ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
            ((F₁.mul F₂).targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A)⁻¹ *
          (((openNorm (F₁.fixedField hd_cont hd_surj) H
            (F₁.fixedField_le hd_cont hd_surj)
            (F₁.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A) *
            ((openNorm (F₂.fixedField hd_cont hd_surj) H
            (F₂.fixedField_le hd_cont hd_surj)
            (F₂.targetPrime hd_cont hd_surj v) : Fixed (A := A) H) : A))) := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, u, τ, c,
    hu, hc, hτ, heq, hnorm⟩ :=
      F₁.exists_conjugatedNormFinCorrection F₂ hd_cont hd_surj
        hsupport v φ hφ
  let uU : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L) :=
    ⟨(u : A), fun i => u.2 ⟨i.1, hIW i.2⟩⟩
  let Nu : fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H) :=
    unramifiedNorm D.degree.toMonoidHom L H hLH uU
  have hfix : φ.1 • (Nu : A) = (Nu : A) :=
    actual_unramifiedNorm_fixed_of_correctionEquation
      D.degree.toMonoidHom H L hLH W hWH hIW hnormal φ
      u τ c hτ heq
  obtain ⟨z, hz⟩ := actual_fixedUpper_of_normalizedFrobenius
    D hmodule H φ hφ Nu hfix
  exact ⟨W, hWH, hWL, hIW, u, hu, z, hz, hz.trans hnorm⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PowerCentralModuloInertia.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- An element of a normal finite stage that meets upper inertia in lower
inertia commutes with upper inertia modulo lower inertia. -/
theorem actual_stageElement_commutes_inertia_mod_lower
    (D : DegreeData G (ZP P)) (H L W : OpenSubgroup G)
    (hWH : W ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (k τ : H) (hk : (k : G) ∈ W)
    (hτ : (τ : G) ∈ D.degree.toMonoidHom.ker) :
    (τ : G) * (k : G) * (τ : G)⁻¹ * (k : G)⁻¹ ∈
      unramifiedSubgroup D.degree.toMonoidHom L := by
  let d := D.degree.toMonoidHom
  have hconj : (τ : G) * (k : G) * (τ : G)⁻¹ ∈ W :=
    hWN τ τ.2 k hk
  have hcW : (τ : G) * (k : G) * (τ : G)⁻¹ * (k : G)⁻¹ ∈ W :=
    W.toSubgroup.mul_mem hconj (W.toSubgroup.inv_mem hk)
  have hcKer : (τ : G) * (k : G) * (τ : G)⁻¹ * (k : G)⁻¹ ∈ d.ker := by
    change d ((τ : G) * (k : G) * (τ : G)⁻¹ * (k : G)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    have hτd : d (τ : G) = 1 := hτ
    simp [hτd]
  exact ⟨hWker ⟨hcW, hcKer⟩, hcKer⟩

/-- The same commutator bound holds for every element of the upper group,
since the degree target is abelian. -/
theorem actual_stageElement_central_mod_lower
    (D : DegreeData G (ZP P)) (H L W : OpenSubgroup G)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (k g : H) (hk : (k : G) ∈ W) :
    (g : G) * (k : G) * (g : G)⁻¹ * (k : G)⁻¹ ∈
      unramifiedSubgroup D.degree.toMonoidHom L := by
  let d := D.degree.toMonoidHom
  have hconj : (g : G) * (k : G) * (g : G)⁻¹ ∈ W :=
    hWN g g.2 k hk
  have hcW : (g : G) * (k : G) * (g : G)⁻¹ * (k : G)⁻¹ ∈ W :=
    W.toSubgroup.mul_mem hconj (W.toSubgroup.inv_mem hk)
  have hcKer : (g : G) * (k : G) * (g : G)⁻¹ * (k : G)⁻¹ ∈ d.ker := by
    change d ((g : G) * (k : G) * (g : G)⁻¹ * (k : G)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_comm]
  exact ⟨hWker ⟨hcW, hcKer⟩, hcKer⟩

/-- The common normal stage for the three selected primes has no extra
degree-zero elements. -/
theorem DworkFiniteLift.exists_conjugatedCommonStage_inertiaExact
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (φ : H) :
    ∃ (W : OpenSubgroup G) (hWH : W ≤ H) (hWL : W ≤ L),
      unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup ∧
      (∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W) ∧
      W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup := by
  obtain ⟨W, hWH, hWL, hIW, hWN, hW₁, _, _, _⟩ :=
    F₁.exists_conjugatedCommonOrbitStage F₂ hd_cont hd_surj φ
  refine ⟨W, hWH, hWL, hIW, hWN, ?_⟩
  intro x hx
  exact F₁.fixedField_inertia_le_lower hd_cont hd_surj hsupport
    ⟨hW₁ hx.1, hx.2⟩

/-- The index power of a normalized Frobenius element commutes with upper
inertia modulo the lower inertia subgroup. -/
theorem actual_frobeniusIndexPower_commutes_inertia_mod_lower
    (D : DegreeData G (ZP P)) (H L W : OpenSubgroup G)
    (hWH : W ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (φ τ : H) (hτ : (τ : G) ∈ D.degree.toMonoidHom.ker) :
    (τ : G) * ((φ : G) ^ (W.toSubgroup.subgroupOf H.toSubgroup).index) *
      (τ : G)⁻¹ *
      ((φ : G) ^ (W.toSubgroup.subgroupOf H.toSubgroup).index)⁻¹ ∈
      unramifiedSubgroup D.degree.toMonoidHom L := by
  let k : H := φ ^ (W.toSubgroup.subgroupOf H.toSubgroup).index
  letI : (W.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hWH).mpr
      (fun x g hx hg => hWN g hg x hx)
  have hk : (k : G) ∈ W :=
    (W.toSubgroup.subgroupOf H.toSubgroup).pow_index_mem φ
  simpa [k, Subgroup.coe_pow] using
    actual_stageElement_commutes_inertia_mod_lower D H L W hWH hWN
      hWker k τ hk hτ

/-- A power-generated unramified stage sits below any closed stage that
contains its generator and lower inertia. -/
theorem actual_frobeniusPowerStage_le
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (L W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (s : G) (hsW : s ∈ W)
    (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ L)
    (n : ℕ) (hn : n ≠ 0)
    (hds : D.degree.toMonoidHom s = Multiplicative.ofAdd (n : ZP P)) :
    frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj
      L s q hq hsq n hn hds ≤ W := by
  intro x hx
  change x ∈ (Subgroup.zpowers s ⊔
    (L.toSubgroup ⊓ D.degree.toMonoidHom.ker)).topologicalClosure at hx
  have hgen : Subgroup.zpowers s ⊔
      (L.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ W.toSubgroup := by
    exact sup_le (Subgroup.zpowers_le.mpr hsW) hIW
  exact (Subgroup.topologicalClosure_minimal _ hgen W.isClosed) hx

/-- The subgroup generated by a finite-stage element and lower inertia is
normal in the upper group when the finite stage has the exact inertia
intersection. -/
theorem actual_powerGeneratedStage_normal
    (D : DegreeData G (ZP P)) (H L W : OpenSubgroup G)
    (hLH : L ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (s : H) (hsW : (s : G) ∈ W) :
    ∀ g ∈ H, ∀ x ∈
      (Subgroup.zpowers (s : G) ⊔
        unramifiedSubgroup D.degree.toMonoidHom L).topologicalClosure,
      g * x * g⁻¹ ∈
        (Subgroup.zpowers (s : G) ⊔
          unramifiedSubgroup D.degree.toMonoidHom L).topologicalClosure := by
  let I := unramifiedSubgroup D.degree.toMonoidHom L
  let B := Subgroup.zpowers (s : G) ⊔ I
  intro g hg x hx
  have hI : ∀ y ∈ I, g * y * g⁻¹ ∈ I := by
    intro y hy
    have hyL : y ∈ L := hy.1
    have hyKer : y ∈ D.degree.toMonoidHom.ker := hy.2
    have hconjL : g * y * g⁻¹ ∈ L :=
      (Subgroup.normal_subgroupOf_iff hLH).mp hLN y g hyL hg
    have hconjKer : g * y * g⁻¹ ∈ D.degree.toMonoidHom.ker :=
      (inferInstance : D.degree.toMonoidHom.ker.Normal).conj_mem y hyKer g
    exact ⟨hconjL, hconjKer⟩
  have hsconj : g * (s : G) * g⁻¹ ∈ B := by
    have hc := actual_stageElement_central_mod_lower D H L W hWN hWker
      s ⟨g, hg⟩ hsW
    have heq : g * (s : G) * g⁻¹ =
        (g * (s : G) * g⁻¹ * (s : G)⁻¹) * (s : G) := by
      group
    rw [heq]
    exact B.mul_mem (show _ ∈ B from (le_sup_right : I ≤ B) hc)
      (show _ ∈ B from (le_sup_left : Subgroup.zpowers (s : G) ≤ B)
        (Subgroup.mem_zpowers _))
  have hB : ∀ y ∈ B, g * y * g⁻¹ ∈ B := by
    intro y hy
    change y ∈ Subgroup.zpowers (s : G) ⊔ I at hy
    rw [Subgroup.sup_eq_closure] at hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
        rcases hz with hz | hz
        · have hzp : Subgroup.zpowers (s : G) ≤
              (Subgroup.zpowers (s : G) ⊔ I) := le_sup_left
          obtain ⟨n, rfl⟩ := hz
          have hp : (g * (s : G) * g⁻¹) ^ n ∈ B := B.zpow_mem hsconj n
          simpa only [conj_zpow] using hp
        · exact (le_sup_right : I ≤ B) (hI z hz)
    | one => simp
    | mul a b ha hb hha hhb =>
        rw [show g * (a * b) * g⁻¹ =
          (g * a * g⁻¹) * (g * b * g⁻¹) by group]
        exact B.mul_mem hha hhb
    | inv a ha hha =>
        have hp : (g * a * g⁻¹)⁻¹ ∈ B := B.inv_mem hha
        convert hp using 1 <;> group
  change g * x * g⁻¹ ∈ B.topologicalClosure
  apply map_mem_closure (IsTopologicalGroup.continuous_conj g) hx
  exact hB


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PowerStageNormalRefinement.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- A power-generated Frobenius field refines both a common normal stage and
an arbitrary open target containing its generator. Its inertia intersection
is exactly the lower inertia, and it is normal in the upper field. -/
theorem actual_powerStage_normal_refinement
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (H L W M : OpenSubgroup G) (hLH : L ≤ H) (hWH : W ≤ H)
    (hMH : M ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hIM : unramifiedSubgroup D.degree.toMonoidHom L ≤ M.toSubgroup)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (s : H) (hsW : (s : G) ∈ W) (hsM : (s : G) ∈ M)
    (q : ℕ) (hq : q ≠ 0) (hsq : (s : G) ^ q ∈ L)
    (hsupport : HasPrimeSupport P q)
    (n : ℕ) (hn : n ≠ 0)
    (hds : D.degree.toMonoidHom (s : G) =
      Multiplicative.ofAdd (n : ZP P)) :
    let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj L (s : G) q hq hsq n hn hds
    S ≤ W ∧ S ≤ M ∧
      (∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S) ∧
      S.toSubgroup ⊓ D.degree.toMonoidHom.ker =
        unramifiedSubgroup D.degree.toMonoidHom L := by
  dsimp only
  have hSW := actual_frobeniusPowerStage_le D hd_cont hd_surj L W
    hIW (s : G) hsW q hq hsq n hn hds
  have hSM := actual_frobeniusPowerStage_le D hd_cont hd_surj L M
    hIM (s : G) hsM q hq hsq n hn hds
  have hnormal := actual_powerGeneratedStage_normal D H L W hLH hWN
    hWker s hsW
  have hsnorm : (s : G) ∈ Subgroup.normalizer L.toSubgroup := by
    apply (Subgroup.mem_normalizer_iff (H := L.toSubgroup)).mpr
    intro x
    constructor
    · intro hx
      exact (Subgroup.normal_subgroupOf_iff hLH).mp hLN x s hx s.2
    · intro hx
      have hi : (s : G)⁻¹ ∈ H := H.inv_mem s.2
      have hh := (Subgroup.normal_subgroupOf_iff hLH).mp hLN
        (s * x * s⁻¹) (s : G)⁻¹ hx hi
      have heq : (s : G)⁻¹ * ((s : G) * x * (s : G)⁻¹) *
          ((s : G)⁻¹)⁻¹ = x := by group
      change (s : G)⁻¹ * ((s : G) * x * (s : G)⁻¹) *
        ((s : G)⁻¹)⁻¹ ∈ L.toSubgroup at hh
      rw [heq] at hh
      exact hh
  exact ⟨hSW, hSM, hnormal,
    frobeniusFixedOpenSubgroup_inf_ker D.degree.toMonoidHom hd_cont
      hd_surj L (s : G) q hq hsq hsnorm hsupport n hn hds⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301DeepLowerStage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- Intersect the original lower field with an arbitrary normal target level.
Its inertia is contained in the target, and the resulting extension stays
normal over the upper field. -/
theorem actual_deepLowerStage_normal
    (d : G →* Multiplicative (ZP P))
    (H L M : OpenSubgroup G) (hLH : L ≤ H) (hMH : M ≤ H)
    (hLN : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M) :
    let T := L ⊓ M
    T ≤ L ∧ T ≤ M ∧ T ≤ H ∧
      unramifiedSubgroup d T ≤ M.toSubgroup ∧
      (∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T) := by
  dsimp only
  refine ⟨inf_le_left, inf_le_right, inf_le_left.trans hLH, ?_, ?_⟩
  · exact (inf_le_left : unramifiedSubgroup d (L ⊓ M) ≤
      (L ⊓ M).toSubgroup).trans (show (L ⊓ M).toSubgroup ≤ M.toSubgroup
        from inf_le_right)
  · intro g hg x hx
    exact ⟨hLN g hg x hx.1, hMN g hg x hx.2⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PowerInTarget.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- A positive power of an arithmetic Frobenius lift lies simultaneously in
the common normal stage and any requested normal target stage. A further
finite-index power lies in the deep lower field. -/
theorem actual_frobeniusPower_in_target
    (D : DegreeData G (ZP P))
    (H L W M : OpenSubgroup G) (hLH : L ≤ H)
    (hWH : W ≤ H) (hMH : M ≤ H)
    (hLN : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (s : H) (n q : ℕ), 0 < n ∧ 0 < q ∧
      q = ((L ⊓ M).toSubgroup.subgroupOf H.toSubgroup).index ∧
      (s : G) ∈ W ∧ (s : G) ∈ M ∧
      (s : G) ^ q ∈ L ⊓ M ∧
      D.degree.toMonoidHom (s : G) =
        Multiplicative.ofAdd
          ((n * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
  let R := W ⊓ M
  let J : Subgroup H := R.toSubgroup.subgroupOf H.toSubgroup
  let T := L ⊓ M
  let K : Subgroup H := T.toSubgroup.subgroupOf H.toSubgroup
  letI : J.Normal := (Subgroup.normal_subgroupOf_iff
    (show R ≤ H from (inf_le_left.trans hWH))).mpr (by
      intro x g hx hg
      exact ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩)
  letI : K.Normal := (Subgroup.normal_subgroupOf_iff
    (show T ≤ H from (inf_le_left.trans hLH))).mpr (by
      intro x g hx hg
      exact ⟨hLN g hg x hx.1, hMN g hg x hx.2⟩)
  letI : Finite (H.toSubgroup ⧸ J) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup J H.isOpen
      (R.isOpen.preimage continuous_subtype_val)
  letI : Finite (H.toSubgroup ⧸ K) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup K H.isOpen
      (T.isOpen.preimage continuous_subtype_val)
  have hn : J.index ≠ 0 := J.index_ne_zero_of_finite
  have hq : K.index ≠ 0 := K.index_ne_zero_of_finite
  refine ⟨φ ^ J.index, J.index, K.index, Nat.pos_of_ne_zero hn,
    Nat.pos_of_ne_zero hq, rfl, ?_, ?_, ?_, ?_⟩
  · exact (J.pow_index_mem φ).1
  · exact (J.pow_index_mem φ).2
  · exact K.pow_index_mem (φ ^ J.index)
  · have hraw : D.degree.toMonoidHom (φ : G) =
        Multiplicative.ofAdd ((D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
      apply Multiplicative.ext
      have h := D.residueDegree_nsmul_normalizedDegree H φ
      rw [hφ] at h
      simpa [nsmul_eq_mul] using h.symm
    rw [Subgroup.coe_pow, map_pow, hraw]
    ext p
    simp [mul_comm]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcretePowerTower.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- The power stage built for an arbitrary normal target. -/
theorem actual_exists_normal_powerTower_in_target
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (H L W M : OpenSubgroup G) (hLH : L ≤ H)
    (hWH : W ≤ H) (hMH : M ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (T S : OpenSubgroup G), T ≤ L ∧ T ≤ M ∧ S ≤ W ∧ S ≤ M ∧
      (∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S) ∧
      S.toSubgroup ⊓ D.degree.toMonoidHom.ker =
        unramifiedSubgroup D.degree.toMonoidHom T := by
  let T := L ⊓ M
  let R := W ⊓ M
  have hLN' : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L :=
    fun g hg x hx => (Subgroup.normal_subgroupOf_iff hLH).mp hLN x g hx hg
  have hTH : T ≤ H := inf_le_left.trans hLH
  have hRH : R ≤ H := inf_le_left.trans hWH
  obtain ⟨s, n, q, hn, hq, hqeq, hsW, hsM, hsq, hds⟩ :=
    actual_frobeniusPower_in_target D H L W M hLH hWH hMH
      hLN' hWN hMN φ hφ
  let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj
    T (s : G) q (Nat.ne_of_gt hq) hsq
    (n * D.residueDegree H.toSubgroup)
    (mul_ne_zero (Nat.ne_of_gt hn) (D.residueDegree_open_ne_zero H)) hds
  have hRTker : R.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ T.toSubgroup := by
    intro x hx
    exact ⟨hWker ⟨hx.1.1, hx.2⟩, hx.1.2⟩
  have hTR : unramifiedSubgroup D.degree.toMonoidHom T ≤ R.toSubgroup := by
    intro x hx
    exact ⟨hIW ⟨hx.1.1, hx.2⟩, hx.1.2⟩
  have hTM : unramifiedSubgroup D.degree.toMonoidHom T ≤ M.toSubgroup := by
    intro x hx
    exact hx.1.2
  have hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R := by
    intro g hg x hx
    exact ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩
  letI : (T.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hTH).mpr (by
      intro x g hx hg
      exact ⟨hLN' g hg x hx.1, hMN g hg x hx.2⟩)
  have hsR : (s : G) ∈ R := ⟨hsW, hsM⟩
  have hsupport : HasPrimeSupport P q := by
    rw [hqeq]
    exact relativeIndex_hasPrimeSupport hproP H T hTH
  obtain ⟨hSR, hSM, hSN, hI⟩ :=
    actual_powerStage_normal_refinement D hd_cont hd_surj H T R M
      hTH hRH hMH hRN hTR hTM hRTker s hsR hsM q
      (Nat.ne_of_gt hq) hsq hsupport
      (n * D.residueDegree H.toSubgroup)
      (mul_ne_zero (Nat.ne_of_gt hn) (D.residueDegree_open_ne_zero H)) hds
  exact ⟨T, S, inf_le_left, inf_le_right, hSR.trans inf_le_left,
    hSM, hSN, hI⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CorrectedEquationTargetRefinement.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Restricting a normal fixed-field action to a deeper normal stage
commutes with the natural inclusion of fixed elements. -/
theorem actual_fixedAction_refinement
    (H W R : OpenSubgroup G) (hWH : W ≤ H) (hRW : R ≤ W)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R)
    (g : H) (a : Fixed (A := A) W) :
    actualFixedInclusion R W hRW
      (actualFixedAction H W hWH hWN g a) =
    actualFixedAction H R (hRW.trans hWH) hRN g
      (actualFixedInclusion R W hRW a) := by
  apply Subtype.ext
  rfl

/-- The concrete corrected equation can be moved to any normal target
intersection, preserving all four normalized units. -/
theorem actual_refine_threeCorrection_to_target
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (H W M : OpenSubgroup G) (hWH : W ≤ H) (hMH : M ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (φ : H) (τ : Fin 3 → H)
    (u : Fixed (A := A) W) (c : Fin 3 → Fixed (A := A) W)
    (hu : v.normalizedHom hd_surj W u = 1)
    (hc : ∀ i, v.normalizedHom hd_surj W (c i) = 1)
    (heq : actualFixedAction H W hWH hWN φ u * u⁻¹ =
      ∏ i, actualFixedAction H W hWH hWN (τ i) (c i) *
        (c i)⁻¹) :
    let R := W ⊓ M
    let hRH : R ≤ H := inf_le_left.trans hWH
    let hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R :=
      fun g hg x hx => ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩
    let uR := actualFixedInclusion R W inf_le_left u
    let cR i := actualFixedInclusion R W inf_le_left (c i)
    v.normalizedHom hd_surj R uR = 1 ∧
      (∀ i, v.normalizedHom hd_surj R (cR i) = 1) ∧
      actualFixedAction H R hRH hRN φ uR * uR⁻¹ =
        ∏ i, actualFixedAction H R hRH hRN (τ i) (cR i) *
          (cR i)⁻¹ := by
  dsimp only
  let R := W ⊓ M
  have hRH : R ≤ H := inf_le_left.trans hWH
  have hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R :=
    fun g hg x hx => ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩
  refine ⟨actual_normalizedHom_fixedInclusion_eq_one hd_surj v R W
      inf_le_left u hu,
    fun i => actual_normalizedHom_fixedInclusion_eq_one hd_surj v R W
      inf_le_left (c i) (hc i), ?_⟩
  have h := congrArg (actualFixedInclusion R W inf_le_left) heq
  simp only [map_mul, map_inv, map_prod,
    actual_fixedAction_refinement H W R hWH inf_le_left hWN hRN] at h
  exact h


/-- The upper norm of a refined corrected unit is the original upper norm
raised to the exact index of the target refinement. -/
theorem actual_refinedCorrection_upperNorm_power
    (H W R : OpenSubgroup G) (hWH : W ≤ H) (hRW : R ≤ W)
    (u : Fixed (A := A) W) :
    openNorm R H (hRW.trans hWH)
      (actualFixedInclusion R W hRW u) =
      (openNorm W H hWH u) ^
        (R.toSubgroup.subgroupOf W.toSubgroup).index := by
  calc
    openNorm R H (hRW.trans hWH)
        (actualFixedInclusion R W hRW u) =
      openNorm W H hWH
        (openNorm R W hRW (actualFixedInclusion R W hRW u)) :=
          (actual_openNorm_trans_apply R W H hRW hWH _).symm
    _ = _ := by
      rw [show openNorm R W hRW (actualFixedInclusion R W hRW u) =
        u ^ (R.toSubgroup.subgroupOf W.toSubgroup).index from
        actual_openNorm_fixed_power W R hRW u, map_pow]


/-- The target intersection has exactly the inertia of the deep lower
field; this is the input for the Henselian unit norm lift. -/
theorem actual_targetRefinement_inertia_exact
    (d : G →* Multiplicative (ZP P))
    (L W M : OpenSubgroup G)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hWker : W.toSubgroup ⊓ d.ker ≤ L.toSubgroup) :
    (W ⊓ M).toSubgroup ⊓ d.ker =
      unramifiedSubgroup d (L ⊓ M) := by
  apply le_antisymm
  · intro x hx
    exact ⟨⟨hWker ⟨hx.1.1, hx.2⟩, hx.1.2⟩, hx.2⟩
  · intro x hx
    exact ⟨⟨hIW ⟨hx.1.1, hx.2⟩, hx.1.2⟩, hx.2⟩


/-- Every selected prime pulled from the original common stage acquires
the same normalized valuation at the target intersection. The exponent
records the ramification introduced by the refinement. -/
theorem actual_targetRefinement_threePrimeValuations
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (W M : OpenSubgroup G)
    (p : Fin 3 → Fixed (A := A) W)
    (hp : ∀ i, v.normalizedHom hd_surj W (p i) =
      Multiplicative.ofAdd (1 : ZP P)) :
    let R := W ⊓ M
    let pR i := actualFixedInclusion R W inf_le_left (p i)
    (∀ i, (v.normalizedHom hd_surj R (pR i)) ^
      residueDegree D.degree.toMonoidHom R =
      Multiplicative.ofAdd
        (((R.toSubgroup.subgroupOf W.toSubgroup).index *
          residueDegree D.degree.toMonoidHom W : ℕ) : ZP P)) ∧
    (∀ i j, v.normalizedHom hd_surj R (pR i) =
      v.normalizedHom hd_surj R (pR j)) := by
  dsimp only
  let R := W ⊓ M
  have hval (i : Fin 3) :
      (v.normalizedHom hd_surj R
        (actualFixedInclusion R W inf_le_left (p i))) ^
          residueDegree D.degree.toMonoidHom R =
        Multiplicative.ofAdd
          (((R.toSubgroup.subgroupOf W.toSubgroup).index *
            residueDegree D.degree.toMonoidHom W : ℕ) : ZP P) := by
    rw [actual_normalizedHom_fixedInclusion_pow hd_surj v R W
      inf_le_left (p i), hp]
    ext j
    simp
  refine ⟨hval, ?_⟩
  intro i j
  apply zp_pow_injective
    (residueDegree_ne_zero hd_surj R)
  exact (hval i).trans (hval j).symm


/-- Henselian unit norm surjectivity gives an actual finite unit preimage
of the refined correction. Its upper norm is the exact power forced by
the target-stage index. -/
theorem actual_refinedCorrection_poweredNormPreimage
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H L W M : OpenSubgroup G) (hWH : W ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (hLN : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (u : Fixed (A := A) W)
    (hu : v.normalizedHom hd_surj W u = 1) :
    let R := W ⊓ M
    let V := R ⊓ (L ⊓ M)
    ∃ x : Fixed (A := A) V,
      v.normalizedHom hd_surj V x = 1 ∧
      openNorm V H (inf_le_left.trans (inf_le_left.trans hWH)) x =
        (openNorm W H hWH u) ^
          (R.toSubgroup.subgroupOf W.toSubgroup).index := by
  dsimp only
  let R := W ⊓ M
  let V := R ⊓ (L ⊓ M)
  have hRH : R ≤ H := inf_le_left.trans hWH
  have hVR : V ≤ R := inf_le_left
  have hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R := by
    intro g hg x hx
    exact ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩
  have hVN : ∀ g ∈ R, ∀ x ∈ V, g * x * g⁻¹ ∈ V := by
    intro g hg x hx
    have hgh : g ∈ H := hRH hg
    exact ⟨hRN g hgh x hx.1,
      ⟨hLN g hgh x hx.2.1, hMN g hgh x hx.2.2⟩⟩
  have hIV : R.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ V.toSubgroup := by
    intro x hx
    have hT := (actual_targetRefinement_inertia_exact
      D.degree.toMonoidHom L W M hIW hWker).le hx
    exact ⟨hx.1, hT.1⟩
  obtain ⟨st, _, hst⟩ := D.exists_arithmeticFrobenius R
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd
        (residueDegree D.degree.toMonoidHom R : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  have huR : v.normalizedHom hd_surj R
      (actualFixedInclusion R W inf_le_left u) = 1 :=
    actual_normalizedHom_fixedInclusion_eq_one hd_surj v R W
      inf_le_left u hu
  obtain ⟨x, hxunit, hxnorm⟩ :=
    (hc R V hVR hVN hIV st hst').1
      (actualFixedInclusion R W inf_le_left u) huR
  refine ⟨x, hxunit, ?_⟩
  calc
    openNorm V H (hVR.trans hRH) x =
      openNorm R H hRH (openNorm V R hVR x) :=
        (actual_openNorm_trans_apply V R H hVR hRH x).symm
    _ = openNorm R H hRH
          (actualFixedInclusion R W inf_le_left u) := by rw [hxnorm]
    _ = _ := actual_refinedCorrection_upperNorm_power H W R
      hWH inf_le_left u


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301TargetRefinedHenselCorrection.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- Lift a corrected equation from the new common stage to its lower
inertia stage. The norm-one error is an arithmetic-Frobenius unit
coboundary at the new stage. -/
theorem actual_targetRefined_HenselCorrection
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H R V : OpenSubgroup G) (hRH : R ≤ H) (hVR : V ≤ R)
    (hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R)
    (hVN : ∀ g ∈ H, ∀ x ∈ V, g * x * g⁻¹ ∈ V)
    (hIV : R.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ V.toSubgroup)
    (φ : H) (τ : Fin 3 → H)
    (u : Fixed (A := A) R) (c : Fin 3 → Fixed (A := A) R)
    (hu : v.normalizedHom hd_surj R u = 1)
    (hcunit : ∀ i, v.normalizedHom hd_surj R (c i) = 1)
    (hstar : actualFixedAction H R hRH hRN φ u * u⁻¹ =
      ∏ i, actualFixedAction H R hRH hRN (τ i) (c i) *
        (c i)⁻¹) :
    ∃ (st : R) (uBar : Fixed (A := A) V)
      (cBar : Fin 3 → Fixed (A := A) V)
      (y : Fixed (A := A) V),
      D.normalizedDegree R st =
        Multiplicative.ofAdd (1 : ZP P) ∧
      D.degree.toMonoidHom st.1 =
        Multiplicative.ofAdd
          (residueDegree D.degree.toMonoidHom R : ZP P) ∧
      v.normalizedHom hd_surj V uBar = 1 ∧
      (∀ i, v.normalizedHom hd_surj V (cBar i) = 1) ∧
      v.normalizedHom hd_surj V y = 1 ∧
      openNorm V R hVR uBar = u ∧
      (∀ i, openNorm V R hVR (cBar i) = c i) ∧
      actualFixedAction R V hVR
        (fun z hz x hx => hVN z (hRH hz) x hx) st y * y⁻¹ =
      (actualFixedAction H V (hVR.trans hRH) hVN φ uBar * uBar⁻¹) *
        (∏ i, actualFixedAction H V (hVR.trans hRH) hVN (τ i) (cBar i) *
          (cBar i)⁻¹)⁻¹ := by
  classical
  have hVN' : ∀ z ∈ R, ∀ x ∈ V, z * x * z⁻¹ ∈ V :=
    fun z hz x hx => hVN z (hRH hz) x hx
  obtain ⟨st, hstNormalized, hst⟩ := D.exists_arithmeticFrobenius R
  have hst' : D.degree.toMonoidHom st.1 =
      Multiplicative.ofAdd
        (residueDegree D.degree.toMonoidHom R : ZP P) := by
    simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using hst
  have hsurj := (hc R V hVR hVN' hIV st hst').1
  obtain ⟨uBar, huBar, hnorm⟩ := hsurj u hu
  have hlift (i : Fin 3) := hsurj (c i) (hcunit i)
  choose cBar hcBar hcnorm using hlift
  let δ : Fixed (A := A) V :=
    (actualFixedAction H V (hVR.trans hRH) hVN φ uBar * uBar⁻¹) *
      (∏ i, actualFixedAction H V (hVR.trans hRH) hVN (τ i) (cBar i) *
        (cBar i)⁻¹)⁻¹
  have hδunit : v.normalizedHom hd_surj V δ = 1 := by
    dsimp only [δ]
    simp only [map_mul, map_inv, map_prod, actual_normalizedHom_fixedAction]
    simp only [mul_inv_cancel, Finset.prod_const_one, inv_one, mul_one]
  have hδnorm : openNorm V R hVR δ = 1 := by
    dsimp only [δ]
    simp only [map_mul, map_inv, map_prod,
      actual_openNorm_normalTower_equivariant H R V hRH hVR hRN hVN,
      hnorm, hcnorm]
    rw [hstar, mul_inv_cancel]
  obtain ⟨y, hy, he⟩ := (hc R V hVR hVN' hIV st hst').2
    δ hδunit hδnorm
  refine ⟨st, uBar, cBar, y, ?_, hst', huBar, hcBar, hy, hnorm,
    hcnorm, ?_⟩
  · simpa [IntegralDegreeTarget.positive, zpIntegralTarget] using
      hstNormalized
  apply Subtype.ext
  simpa only [actualFixedAction_coe] using he.symm


/-- Apply the Henselian lift to the actual target intersection of the old
three-prime correction stage. -/
theorem actual_commonCorrection_lift_at_target
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom
      (v.toPValuation hd_surj))
    (H L W M : OpenSubgroup G) (hWH : W ≤ H) (hMH : M ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hMN : ∀ g ∈ H, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (hLN : ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup)
    (φ : H) (τ : Fin 3 → H)
    (u : Fixed (A := A) W) (c : Fin 3 → Fixed (A := A) W)
    (hu : v.normalizedHom hd_surj W u = 1)
    (hcunit : ∀ i, v.normalizedHom hd_surj W (c i) = 1)
    (hstar : actualFixedAction H W hWH hWN φ u * u⁻¹ =
      ∏ i, actualFixedAction H W hWH hWN (τ i) (c i) *
        (c i)⁻¹) :
    let R := W ⊓ M
    let V := R ⊓ (L ⊓ M)
    let uR := actualFixedInclusion R W inf_le_left u
    let cR i := actualFixedInclusion R W inf_le_left (c i)
    ∃ (st : R) (uBar : Fixed (A := A) V)
      (cBar : Fin 3 → Fixed (A := A) V)
      (y : Fixed (A := A) V),
      D.normalizedDegree R st =
        Multiplicative.ofAdd (1 : ZP P) ∧
      v.normalizedHom hd_surj V uBar = 1 ∧
      (∀ i, v.normalizedHom hd_surj V (cBar i) = 1) ∧
      v.normalizedHom hd_surj V y = 1 ∧
      openNorm V R inf_le_left uBar = uR ∧
      (∀ i, openNorm V R inf_le_left (cBar i) = cR i) ∧
      actualFixedAction R V inf_le_left
        (fun z hz x hx =>
          ⟨⟨hWN z (hWH hz.1) x hx.1.1,
              hMN z (hWH hz.1) x hx.1.2⟩,
            ⟨hLN z (hWH hz.1) x hx.2.1,
              hMN z (hWH hz.1) x hx.2.2⟩⟩)
        st y * y⁻¹ =
      (actualFixedAction H V
        (inf_le_left.trans (inf_le_left.trans hWH))
        (fun z hz x hx =>
          ⟨⟨hWN z hz x hx.1.1, hMN z hz x hx.1.2⟩,
            ⟨hLN z hz x hx.2.1, hMN z hz x hx.2.2⟩⟩)
        φ uBar * uBar⁻¹) *
        (∏ i, actualFixedAction H V
          (inf_le_left.trans (inf_le_left.trans hWH))
          (fun z hz x hx =>
            ⟨⟨hWN z hz x hx.1.1, hMN z hz x hx.1.2⟩,
              ⟨hLN z hz x hx.2.1, hMN z hz x hx.2.2⟩⟩)
          (τ i) (cBar i) * (cBar i)⁻¹)⁻¹ := by
  dsimp only
  let R := W ⊓ M
  let V := R ⊓ (L ⊓ M)
  have hRH : R ≤ H := inf_le_left.trans hWH
  have hVR : V ≤ R := inf_le_left
  have hRN : ∀ g ∈ H, ∀ x ∈ R, g * x * g⁻¹ ∈ R :=
    fun g hg x hx => ⟨hWN g hg x hx.1, hMN g hg x hx.2⟩
  have hVN : ∀ g ∈ H, ∀ x ∈ V, g * x * g⁻¹ ∈ V :=
    fun g hg x hx =>
      ⟨⟨hWN g hg x hx.1.1, hMN g hg x hx.1.2⟩,
        ⟨hLN g hg x hx.2.1, hMN g hg x hx.2.2⟩⟩
  have hIV : R.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ V.toSubgroup := by
    intro x hx
    have hT := (actual_targetRefinement_inertia_exact
      D.degree.toMonoidHom L W M hIW hWker).le hx
    exact ⟨hx.1, hT.1⟩
  obtain ⟨huR, hcR, hstarR⟩ :=
    actual_refine_threeCorrection_to_target D hd_surj v H W M
      hWH hMH hWN hMN φ τ u c hu hcunit hstar
  obtain ⟨st, uBar, cBar, y, hst, _, huBar, hcBar, hy,
      hnorm, hcnorm, heq⟩ :=
    actual_targetRefined_HenselCorrection D hd_surj v hc
      H R V hRH hVR hRN hVN hIV φ τ
      (actualFixedInclusion R W inf_le_left u)
      (fun i => actualFixedInclusion R W inf_le_left (c i))
      huR hcR hstarR
  exact ⟨st, uBar, cBar, y, hst, huBar, hcBar, hy, hnorm, hcnorm, heq⟩


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301TargetFrobeniusInertiaDifference.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- The arithmetic Frobenius of a refined field differs from a power of
the original one by an upper inertia element. The power is the exact
relative residue degree. -/
theorem actual_targetFrobenius_inertiaDifference
    (D : DegreeData G (ZP P))
    (H R : OpenSubgroup G) (hRH : R ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (st : R) (hst : D.normalizedDegree R st =
      Multiplicative.ofAdd (1 : ZP P)) :
    let n := (D.subgroupImage R.toSubgroup).relIndex
      (D.subgroupImage H.toSubgroup)
    let τ : H := ⟨(st : G) * (φ : G)⁻¹ ^ n,
      H.toSubgroup.mul_mem (hRH st.2) (H.toSubgroup.pow_mem
        (H.toSubgroup.inv_mem φ.2) n)⟩
    (τ : G) ∈ unramifiedSubgroup D.degree.toMonoidHom H ∧
      (st : G) = (τ : G) * (φ : G) ^ n := by
  dsimp only
  let n := (D.subgroupImage R.toSubgroup).relIndex
    (D.subgroupImage H.toSubgroup)
  let τ : H := ⟨(st : G) * (φ : G)⁻¹ ^ n,
    H.toSubgroup.mul_mem (hRH st.2) (H.toSubgroup.pow_mem
      (H.toSubgroup.inv_mem φ.2) n)⟩
  have hstH : D.normalizedDegree H
      (⟨st.1, hRH st.2⟩ : H) =
      Multiplicative.ofAdd (n : ZP P) := by
    apply Multiplicative.ext
    have h := D.normalizedDegree_tower R H hRH st
    rw [hst] at h
    simpa [n, nsmul_eq_mul] using h.symm
  have hτ : D.normalizedDegree H τ = 1 := by
    change D.normalizedDegree H
      ((⟨st.1, hRH st.2⟩ : H) * φ⁻¹ ^ n) = 1
    rw [map_mul, map_pow, map_inv, hstH, hφ]
    ext p
    simp
  have hker := D.normalizedDegree_ker H
  have hτI : (τ : G) ∈ unramifiedSubgroup D.degree.toMonoidHom H := by
    refine ⟨τ.2, ?_⟩
    have hm : τ ∈ D.inertia.subgroupOf H.toSubgroup := by
      rw [← hker]
      exact hτ
    exact hm
  refine ⟨hτI, ?_⟩
  dsimp [τ]
  group


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301InertiaSaturationNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The second isomorphism theorem identifies inertia cosets with the
ordinary cosets of a normal stage inside its inertia saturation. -/
theorem actual_inertiaSaturation_normValue
    (I W : Subgroup G) (hIW : I ≤ Subgroup.normalizer W)
    (a : fixedSubgroup G A W)
    [Finite ((I ⊔ W : Subgroup G) ⧸ W.subgroupOf (I ⊔ W))]
    [Finite (I ⧸ (I ⊓ W).subgroupOf I)] :
    normValue G A (I ⊔ W) W le_sup_right a =
      normValue G A I (I ⊓ W) inf_le_left
        (⟨a.1, fun j => a.2 ⟨j.1, j.2.2⟩⟩ :
          fixedSubgroup G A (I ⊓ W)) := by
  classical
  have h : W.subgroupOf I = (I ⊓ W).subgroupOf I := by
    ext x
    simp
  letI : (W.subgroupOf I).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hIW
  letI : ((I ⊓ W).subgroupOf I).Normal := h ▸ inferInstance
  letI : (W.subgroupOf (I ⊔ W)).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer hIW
  let e : I ⧸ (I ⊓ W).subgroupOf I ≃
      (I ⊔ W : Subgroup G) ⧸ W.subgroupOf (I ⊔ W) :=
    (QuotientGroup.quotientMulEquivOfEq h.symm).toEquiv.trans
      (QuotientGroup.quotientInfEquivProdNormalizerQuotient
        I W hIW).toEquiv
  let pJ : fixedSubgroup G A (I ⊓ W) :=
    ⟨a.1, fun j => a.2 ⟨j.1, j.2.2⟩⟩
  have hterm (q : I ⧸ (I ⊓ W).subgroupOf I) :
      cosetAction G A (I ⊔ W) W le_sup_right a (e q) =
        cosetAction G A I (I ⊓ W) inf_le_left pJ q := by
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change cosetAction G A (I ⊔ W) W le_sup_right a
        (e (QuotientGroup.mk x)) = (x : G) • a.1
      have he : e (QuotientGroup.mk x) =
          QuotientGroup.mk (⟨x.1, (show I ≤ I ⊔ W from le_sup_left) x.2⟩ : ↥(I ⊔ W)) := by
        simp only [e, Equiv.trans_apply,
          QuotientGroup.quotientInfEquivProdNormalizerQuotient,
          QuotientGroup.quotientKerEquivOfSurjective]
        rfl
      rw [he]
      rfl
  unfold normValue
  letI : Fintype ((I ⊔ W : Subgroup G) ⧸ W.subgroupOf (I ⊔ W)) :=
    Fintype.ofFinite _
  letI : Fintype (I ⧸ (I ⊓ W).subgroupOf I) := Fintype.ofFinite _
  calc
    (∏ q : (I ⊔ W : Subgroup G) ⧸ W.subgroupOf (I ⊔ W),
      cosetAction G A (I ⊔ W) W le_sup_right a q) =
      ∏ q : I ⧸ (I ⊓ W).subgroupOf I,
        cosetAction G A (I ⊔ W) W le_sup_right a (e q) :=
          (e.prod_comp _).symm
    _ = _ := by simp_rw [hterm]; rfl

end Neukirch_ANT_IV_5_Ex2.Parameterized


end

/- Inlined from .workspace/tmp/NT0301InertiaSaturationDwork.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField
open scoped Pointwise

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

theorem actual_lowerInertia_eq_upperInertia_inf_stage
    (d : G →* Multiplicative (ZP P))
    {H L W : OpenSubgroup G} (hLH : L ≤ H)
    (hWL : W ≤ L)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup) :
    unramifiedSubgroup d L =
      unramifiedSubgroup d H ⊓ W.toSubgroup := by
  ext x
  simp only [unramifiedSubgroup, Subgroup.mem_inf]
  constructor
  · intro hx
    exact ⟨⟨hLH hx.1, hx.2⟩, hIW hx⟩
  · intro hx
    exact ⟨hWL hx.2, hx.1.2⟩

theorem actual_normValue_change_upper
    (J K W : Subgroup G) (hWJ : W ≤ J) (hWK : W ≤ K)
    [Finite (J ⧸ W.subgroupOf J)]
    [Finite (K ⧸ W.subgroupOf K)]
    (hJK : J = K) (u : fixedSubgroup G A W) :
    normValue G A J W hWJ u = normValue G A K W hWK u := by
  subst K
  rfl

theorem actual_unramifiedNorm_eq_saturationNorm
    (d : G →* Multiplicative (ZP P))
    {H L W U : OpenSubgroup G} (hLH : L ≤ H)
    (hWL : W ≤ L)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hU : U.toSubgroup =
      unramifiedSubgroup d H ⊔ W.toSubgroup)
    (hWU : W ≤ U)
    (u : Fixed (A := A) W) :
    ((unramifiedNorm d L H hLH
      (⟨u.1, fun x => u.2 ⟨x.1, hIW x.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup d L)) :
        fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
      ((openNorm W U hWU u : Fixed (A := A) U) : A) := by
  let I := unramifiedSubgroup d H
  have hIN : I ≤ Subgroup.normalizer W.toSubgroup := by
    intro g hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    constructor
    · intro hx
      exact hnormal g hg.1 x hx
    · intro hx
      have hgInv : g⁻¹ ∈ H := H.inv_mem hg.1
      have h := hnormal g⁻¹ hgInv (g * x * g⁻¹) hx
      convert h using 1 <;> group
  have hIW_eq : unramifiedSubgroup d L = I ⊓ W.toSubgroup :=
    actual_lowerInertia_eq_upperInertia_inf_stage d hLH hWL hIW
  letI : Finite (I ⧸ (unramifiedSubgroup d L).subgroupOf I) :=
    unramified_quotient_finite d L H
  letI : Finite (I ⧸
      (I ⊓ W.toSubgroup).subgroupOf I) := by
    rw [← hIW_eq]
    exact unramified_quotient_finite d L H
  letI : Finite ((I ⊔ W.toSubgroup : Subgroup G) ⧸
      W.toSubgroup.subgroupOf (I ⊔ W.toSubgroup)) := by
    rw [← hU]
    exact Subgroup.quotient_finite_of_isOpen' U.toSubgroup _
      U.isOpen (W.isOpen.preimage continuous_subtype_val)
  letI : Finite (U.toSubgroup ⧸
      W.toSubgroup.subgroupOf U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' U.toSubgroup _
      U.isOpen (W.isOpen.preimage continuous_subtype_val)
  have hnorm := actual_inertiaSaturation_normValue
    I W.toSubgroup hIN u
  change normValue G A I (unramifiedSubgroup d L)
      (unramifiedSubgroup_mono d hLH)
      (⟨u.1, fun x => u.2 ⟨x.1, hIW x.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup d L)) =
    normValue G A U.toSubgroup W.toSubgroup hWU u
  have hleft : normValue G A I (unramifiedSubgroup d L)
      (unramifiedSubgroup_mono d hLH)
      (⟨u.1, fun x => u.2 ⟨x.1, hIW x.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup d L)) =
      normValue G A I (I ⊓ W.toSubgroup) inf_le_left
        (⟨u.1, fun x => u.2 ⟨x.1, x.2.2⟩⟩ :
          fixedSubgroup G A (I ⊓ W.toSubgroup)) :=
    actual_normValue_change_lower I _ _ _ _
      hIW_eq _ _ rfl
  have hright : normValue G A U.toSubgroup W.toSubgroup hWU u =
      normValue G A (I ⊔ W.toSubgroup) W.toSubgroup le_sup_right u := by
    exact actual_normValue_change_upper U.toSubgroup
      (I ⊔ W.toSubgroup) W.toSubgroup hWU le_sup_right hU u
  exact hleft.trans (hnorm.symm.trans hright.symm)

set_option maxHeartbeats 800000 in
theorem actual_exists_openSaturationNorm
    (d : G →* Multiplicative (ZP P))
    {H L W : OpenSubgroup G} (hLH : L ≤ H)
    (hWH : W ≤ H) (hWL : W ≤ L)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hnormal : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (u : Fixed (A := A) W) :
    ∃ (U : OpenSubgroup G) (hWU : W ≤ U), U ≤ H ∧
      ((unramifiedNorm d L H hLH
        (⟨u.1, fun x => u.2 ⟨x.1, hIW x.2⟩⟩ :
          fixedSubgroup G A (unramifiedSubgroup d L)) :
          fixedSubgroup G A (unramifiedSubgroup d H)) : A) =
        ((openNorm W U hWU u :
          Fixed (A := A) U) : A) := by
  let U : OpenSubgroup G :=
    ⟨unramifiedSubgroup d H ⊔ W.toSubgroup,
      Subgroup.isOpen_mono le_sup_right W.isOpen⟩
  have hWU : W ≤ U := by
    intro x hx
    exact (show W.toSubgroup ≤ U.toSubgroup from
      (le_sup_right : W.toSubgroup ≤
        unramifiedSubgroup d H ⊔ W.toSubgroup)) hx
  have hUH : U ≤ H := by
    intro x hx
    exact (sup_le (inf_le_left : unramifiedSubgroup d H ≤ H.toSubgroup)
      hWH) hx
  refine ⟨U, hWU, hUH, ?_⟩
  simpa only using
    (actual_unramifiedNorm_eq_saturationNorm d hLH hWL
      hIW hnormal (show U.toSubgroup =
        unramifiedSubgroup d H ⊔ W.toSubgroup from rfl) hWU u)

/-- The inertia saturation of a stage normal in H remains normal in H. -/
theorem actual_openSaturation_normal
    (d : G →* Multiplicative (ZP P))
    (H W U : OpenSubgroup G) (hWH : W ≤ H)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hU : U.toSubgroup =
      unramifiedSubgroup d H ⊔ W.toSubgroup) :
    (U.toSubgroup.subgroupOf H.toSubgroup).Normal := by
  let I : Subgroup G := unramifiedSubgroup d H
  have hIN : (I.subgroupOf H.toSubgroup).Normal := by
    apply (Subgroup.normal_subgroupOf_iff inf_le_left).2
    intro z t hz ht
    refine ⟨H.toSubgroup.mul_mem (H.toSubgroup.mul_mem ht hz.1)
      (H.toSubgroup.inv_mem ht), ?_⟩
    exact (inferInstance : d.ker.Normal).conj_mem z hz.2 t
  have hWNormal : (W.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hWH).mpr
      (fun x g hx hg => hWN g hg x hx)
  letI := hWNormal
  letI := hIN
  have hEq : U.toSubgroup.subgroupOf H.toSubgroup =
      I.subgroupOf H.toSubgroup ⊔
        W.toSubgroup.subgroupOf H.toSubgroup := by
    rw [hU]
    exact Subgroup.subgroupOf_sup inf_le_left hWH
  rw [hEq]
  infer_instance

theorem actual_openSaturation_le_lowerHull
    (d : G →* Multiplicative (ZP P))
    (H L W U : OpenSubgroup G) (hWL : W ≤ L)
    (hU : U.toSubgroup =
      unramifiedSubgroup d H ⊔ W.toSubgroup) :
    U.toSubgroup ≤
      unramifiedSubgroup d H ⊔ L.toSubgroup := by
  rw [hU]
  exact sup_le
    (le_sup_left : unramifiedSubgroup d H ≤
      unramifiedSubgroup d H ⊔ L.toSubgroup)
    ((show W.toSubgroup ≤ L.toSubgroup from hWL).trans
      (le_sup_right : L.toSubgroup ≤
      unramifiedSubgroup d H ⊔ L.toSubgroup))

/-- Saturating W by upper inertia adds no new element inside L. -/
theorem actual_openSaturation_inf_lower
    (d : G →* Multiplicative (ZP P))
    (H L W U : OpenSubgroup G) (hWL : W ≤ L)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hIN : unramifiedSubgroup d H ≤
      Subgroup.normalizer W.toSubgroup)
    (hU : U.toSubgroup =
      unramifiedSubgroup d H ⊔ W.toSubgroup) :
    U.toSubgroup ⊓ L.toSubgroup = W.toSubgroup := by
  apply le_antisymm
  · intro x hx
    have hprod : x ∈
        (unramifiedSubgroup d H : Set G) * (W.toSubgroup : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right
        (unramifiedSubgroup d H) W.toSubgroup hIN]
      exact hU ▸ hx.1
    obtain ⟨i, hi, w, hw, hix⟩ := hprod
    have hiL : i ∈ L := by
      have hwL : w ∈ L := hWL hw
      have hixL : i * w ∈ L := by
        change i * w = x at hix
        rw [hix]
        exact hx.2
      have : i = (i * w) * w⁻¹ := by group
      rw [this]
      exact L.toSubgroup.mul_mem hixL (L.toSubgroup.inv_mem hwL)
    have hiW : i ∈ W := hIW ⟨hiL, hi.2⟩
    have : x = i * w := hix.symm
    rw [this]
    exact W.toSubgroup.mul_mem hiW hw
  · exact le_inf (le_sup_right.trans_eq hU.symm)
      (show W.toSubgroup ≤ L.toSubgroup from hWL)

/-- The saturation and lower field generate the full unramified hull. -/
theorem actual_openSaturation_sup_lower
    (d : G →* Multiplicative (ZP P))
    (H L W U : OpenSubgroup G) (hWL : W ≤ L)
    (hU : U.toSubgroup =
      unramifiedSubgroup d H ⊔ W.toSubgroup) :
    U.toSubgroup ⊔ L.toSubgroup =
      unramifiedSubgroup d H ⊔ L.toSubgroup := by
  rw [hU]
  apply le_antisymm
  · exact sup_le
      (sup_le
        (le_sup_left : unramifiedSubgroup d H ≤
          unramifiedSubgroup d H ⊔ L.toSubgroup)
        ((show W.toSubgroup ≤ L.toSubgroup from hWL).trans
          (le_sup_right : L.toSubgroup ≤
            unramifiedSubgroup d H ⊔ L.toSubgroup)))
      (le_sup_right : L.toSubgroup ≤
        unramifiedSubgroup d H ⊔ L.toSubgroup)
  · exact sup_le
      ((le_sup_left : unramifiedSubgroup d H ≤
        unramifiedSubgroup d H ⊔ W.toSubgroup).trans
        (le_sup_left : unramifiedSubgroup d H ⊔ W.toSubgroup ≤
          (unramifiedSubgroup d H ⊔ W.toSubgroup) ⊔ L.toSubgroup))
      (le_sup_right : L.toSubgroup ≤
        (unramifiedSubgroup d H ⊔ W.toSubgroup) ⊔ L.toSubgroup)


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SaturatedCorrectionBundle.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The concrete three-prime ratio is an undivided open norm to the
inertia saturation of a normal corrected stage. -/
theorem DworkFiniteLift.exists_saturatedOpenNorm_correctionBundle
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (W U : OpenSubgroup G) (hWH : W ≤ H)
      (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (hWU : W ≤ U) (u : Fixed (A := A) W) (τ : Fin 3 → H)
      (c : Fin 3 → Fixed (A := A) W), W ≤ L ∧
      unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup ∧ U ≤ H ∧
      (U.toSubgroup.subgroupOf H.toSubgroup).Normal ∧
      v.normalizedHom hd_surj W u = 1 ∧
      (∀ i, v.normalizedHom hd_surj W (c i) = 1) ∧
      (∀ i, (τ i).1 ∈ unramifiedSubgroup D.degree.toMonoidHom H) ∧
      actualFixedAction H W hWH hWN φ u * u⁻¹ =
        ∏ i, actualFixedAction H W hWH hWN (τ i)
          (c i) * (c i)⁻¹ ∧
      U.toSubgroup =
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup ∧
      U.toSubgroup ≤
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup ∧
      U.toSubgroup ⊓ L.toSubgroup = W.toSubgroup ∧
      U.toSubgroup ⊔ L.toSubgroup =
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup ∧
      v.normalizedHom hd_surj U (openNorm W U hWU u) = 1 ∧
      ((openNorm W U hWU u : Fixed (A := A) U) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A) *
        ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A))) := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, u, τ, c,
    hu, hc, hτ, heq, hratio⟩ :=
    F₁.exists_conjugatedNormFinCorrection F₂ hd_cont hd_surj
      hsupport v φ hφ
  let U : OpenSubgroup G :=
    ⟨unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup,
      Subgroup.isOpen_mono le_sup_right W.isOpen⟩
  have hWU : W ≤ U := by
    intro x hx
    exact (show W.toSubgroup ≤ U.toSubgroup from
      (le_sup_right : W.toSubgroup ≤
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup)) hx
  have hUH : U ≤ H := by
    intro x hx
    exact (sup_le
      (inf_le_left : unramifiedSubgroup D.degree.toMonoidHom H ≤ H.toSubgroup)
      hWH) hx
  have hsat := actual_unramifiedNorm_eq_saturationNorm
    D.degree.toMonoidHom hLH hWL hIW hnormal
    (show U.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup from rfl)
    hWU u
  have hUN : (U.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    actual_openSaturation_normal D.degree.toMonoidHom
      H W U hWH hnormal rfl
  have huU : v.normalizedHom hd_surj U (openNorm W U hWU u) = 1 := by
    have h : (actualFiniteUnitNorm hd_surj v U W hWU
      ⟨u, hu⟩).1 = openNorm W U hWU u := rfl
    rw [← h]
    exact (actualFiniteUnitNorm hd_surj v U W hWU ⟨u, hu⟩).2
  have hUL : U.toSubgroup ≤
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup :=
    actual_openSaturation_le_lowerHull D.degree.toMonoidHom
      H L W U hWL rfl
  have hIU : unramifiedSubgroup D.degree.toMonoidHom H ≤
      Subgroup.normalizer W.toSubgroup := by
    intro g hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    constructor
    · exact hnormal g hg.1 x
    · intro hx
      have hgInv : g⁻¹ ∈ H := H.inv_mem hg.1
      have h := hnormal g⁻¹ hgInv (g * x * g⁻¹) hx
      convert h using 1 <;> group
  have hULinf : U.toSubgroup ⊓ L.toSubgroup = W.toSubgroup :=
    actual_openSaturation_inf_lower D.degree.toMonoidHom
      H L W U hWL hIW hIU rfl
  have hULsup : U.toSubgroup ⊔ L.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup :=
    actual_openSaturation_sup_lower D.degree.toMonoidHom
      H L W U hWL rfl
  refine ⟨W, U, hWH, hnormal, hWU, u, τ, c, hWL, hIW, hUH, hUN, hu, hc, hτ, heq,
    ?_, hUL, hULinf, hULsup, huU, ?_⟩
  · rfl
  · exact hsat.symm.trans hratio


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301GeneralInertiaFrobeniusNorm.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The finite norm from any stage inside L containing lower inertia is
the Frobenius orbit of its actual relative inertia norm. -/
theorem actual_openNorm_eq_frobeniusOrbit_unramifiedNorm
    (D : DegreeData G (ZP P))
    (H L S : OpenSubgroup G) (hLH : L ≤ H) (hSL : S ≤ L)
    (hIS : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) S) :
    let n := (actualNormalizedDegreeImage D H S (hSL.trans hLH)).index
    ((openNorm S H (hSL.trans hLH) p : Fixed (A := A) H) : A) =
      ∏ i ∈ Finset.range n,
        φ.1 ^ i •
          ((unramifiedNorm D.degree.toMonoidHom L H hLH
            (⟨p.1, fun j => p.2 ⟨j.1, hIS j.2⟩⟩ :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
              fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) := by
  dsimp only
  let I := unramifiedSubgroup D.degree.toMonoidHom H
  let J := I ⊓ S.toSubgroup
  let K := unramifiedSubgroup D.degree.toMonoidHom L
  have hJ : J = K :=
    (actual_lowerInertia_eq_upperInertia_inf_stage
      D.degree.toMonoidHom hLH hSL hIS).symm
  letI : Finite (I ⧸ K.subgroupOf I) :=
    unramified_quotient_finite D.degree.toMonoidHom L H
  letI : Finite (I ⧸ J.subgroupOf I) := by
    rw [hJ]
    infer_instance
  have hfinite :
      Finite (((H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G) ⧸
        ((H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G) ⊓
          S.toSubgroup).subgroupOf
          (H.toSubgroup ⊓ D.degree.toMonoidHom.ker : Subgroup G))) := by
    change Finite (I ⧸ J.subgroupOf I)
    infer_instance
  letI := hfinite
  have hnorm := actualNormalizedDegree_openNorm_orbit
    D H S (hSL.trans hLH) φ hφ p
  dsimp only at hnorm
  change ((openNorm S H (hSL.trans hLH) p :
      Fixed (A := A) H) : A) =
    ∏ i ∈ Finset.range (actualNormalizedDegreeImage D H S
      (hSL.trans hLH)).index,
      φ.1 ^ i • normValue G A I J (fun _ hx => hx.1)
        (⟨p.1, fun j => p.2 ⟨j.1, j.2.2⟩⟩ :
          fixedSubgroup G A J) at hnorm
  have hfactor : normValue G A I J (fun _ hx => hx.1)
        (⟨p.1, fun j => p.2 ⟨j.1, j.2.2⟩⟩ :
          fixedSubgroup G A J) =
      ((unramifiedNorm D.degree.toMonoidHom L H hLH
        (⟨p.1, fun j => p.2 ⟨j.1, hIS j.2⟩⟩ :
          fixedSubgroup G A K) : fixedSubgroup G A I) : A) := by
    exact actual_normValue_change_lower I J K (fun _ hx => hx.1)
      (unramifiedSubgroup_mono D.degree.toMonoidHom hLH)
      hJ _ _ rfl
  simpa only [hfactor] using hnorm

/-- If the inertia norm descends to H, the ordinary finite norm is
its exact Frobenius orbit power. -/
theorem actual_openNorm_eq_fixedInertiaNorm_power
    (D : DegreeData G (ZP P))
    (H L S : OpenSubgroup G) (hLH : L ≤ H) (hSL : S ≤ L)
    (hIS : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P))
    (p : Fixed (A := A) S) (z : Fixed (A := A) H)
    (hz : ((unramifiedNorm D.degree.toMonoidHom L H hLH
      (⟨p.1, fun j => p.2 ⟨j.1, hIS j.2⟩⟩ :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
        fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
      (z : A)) :
    openNorm S H (hSL.trans hLH) p =
      z ^ (actualNormalizedDegreeImage D H S (hSL.trans hLH)).index := by
  apply Subtype.ext
  have h := actual_openNorm_eq_frobeniusOrbit_unramifiedNorm
    D H L S hLH hSL hIS φ hφ p
  dsimp only at h
  simp_rw [hz] at h
  have hterm (i : ℕ) : φ.1 ^ i • (z : A) = (z : A) := by
    exact z.2 ⟨φ.1 ^ i, H.pow_mem φ.2 i⟩
  simp_rw [hterm] at h
  simpa only [Finset.prod_const, Finset.card_range] using h


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteRatioPowerComparison.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The concrete three-prime ratio has a finite corrected unit whose
ordinary upper norm is the ratio raised to the exact Frobenius orbit
index. -/
theorem DworkFiniteLift.exists_productRatio_finiteNormPower
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    let ratio : Fixed (A := A) H :=
      (openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
        ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
        ((F₁.mul F₂).targetPrime hd_cont hd_surj v))⁻¹ *
      (openNorm (F₁.fixedField hd_cont hd_surj) H
        (F₁.fixedField_le hd_cont hd_surj)
        (F₁.targetPrime hd_cont hd_surj v) *
       openNorm (F₂.fixedField hd_cont hd_surj) H
        (F₂.fixedField_le hd_cont hd_surj)
        (F₂.targetPrime hd_cont hd_surj v))
    ∃ (W : OpenSubgroup G) (hWL : W ≤ L)
      (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
      (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
      (u : Fixed (A := A) W) (τ : Fin 3 → H)
      (c : Fin 3 → Fixed (A := A) W),
      v.normalizedHom hd_surj W u = 1 ∧
      (∀ i, v.normalizedHom hd_surj W (c i) = 1) ∧
      (∀ i, (τ i).1 ∈ unramifiedSubgroup D.degree.toMonoidHom H) ∧
      actualFixedAction H W (hWL.trans hLH) hWN φ u * u⁻¹ =
        ∏ i, actualFixedAction H W (hWL.trans hLH) hWN (τ i)
          (c i) * (c i)⁻¹ ∧
      openNorm W H (hWL.trans hLH) u =
        ratio ^ (actualNormalizedDegreeImage D H W
          (hWL.trans hLH)).index := by
  dsimp only
  obtain ⟨W, hWH, hWL, hIW, hWN, u, τ, c,
    hu, hc, hτ, heq, hratio⟩ :=
    F₁.exists_conjugatedNormFinCorrection F₂ hd_cont hd_surj
      hsupport v φ hφ
  let ratio : Fixed (A := A) H :=
    (openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
        ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
        ((F₁.mul F₂).targetPrime hd_cont hd_surj v))⁻¹ *
      (openNorm (F₁.fixedField hd_cont hd_surj) H
        (F₁.fixedField_le hd_cont hd_surj)
        (F₁.targetPrime hd_cont hd_surj v) *
       openNorm (F₂.fixedField hd_cont hd_surj) H
        (F₂.fixedField_le hd_cont hd_surj)
        (F₂.targetPrime hd_cont hd_surj v))
  have hratio' : ((unramifiedNorm D.degree.toMonoidHom L H hLH
    (⟨u.1, fun j => u.2 ⟨j.1, hIW j.2⟩⟩ :
      fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom L)) :
      fixedSubgroup G A (unramifiedSubgroup D.degree.toMonoidHom H)) : A) =
      (ratio : A) := by
    simpa only [ratio] using hratio
  have hnorm := actual_openNorm_eq_fixedInertiaNorm_power D H L W
    hLH hWL hIW φ hφ u ratio hratio'
  refine ⟨W, hWL, hIW, hWN, u, τ, c, hu, hc, hτ, ?_, hnorm⟩
  exact heq


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301PowerStageCyclicQuotient.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {P : Set Nat.Primes}

/-- An open normal subgroup containing lower inertia absorbs the closure
in the Frobenius field, so every coset is a power of its generator. -/
theorem actual_powerStage_power_representative
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (T W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom T ≤ W.toSubgroup)
    (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ T)
    (n : ℕ) (hn : n ≠ 0)
    (hds : D.degree.toMonoidHom s =
      Multiplicative.ofAdd (n : ZP P))
    (hWN : ∀ g ∈
      frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds,
      ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (x : G)
    (hx : x ∈ frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds) :
    ∃ k : ℤ, ∃ w : G, w ∈ W ∧ s ^ k * w = x := by
  let K : Subgroup G := Subgroup.zpowers s ⊔ W.toSubgroup
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_mono (le_sup_right : W.toSubgroup ≤ K) W.isOpen
  have hKclosed : IsClosed (K : Set G) := K.isClosed_of_isOpen hKopen
  have hbase : Subgroup.zpowers s ⊔
      (T.toSubgroup ⊓ D.degree.toMonoidHom.ker) ≤ K :=
    sup_le_sup le_rfl hIW
  have hfield :
      (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup ≤ K :=
    Subgroup.topologicalClosure_minimal _ hbase hKclosed
  have hsS : s ∈ frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds :=
    mem_frobeniusFixedOpenSubgroup_generator D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds
  have hsN : s ∈ Subgroup.normalizer W.toSubgroup := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    constructor
    · exact hWN s hsS y
    · intro hy
      have hsInv :
          s⁻¹ ∈ frobeniusFixedOpenSubgroup D.degree.toMonoidHom
            hd_cont hd_surj T s q hq hsq n hn hds :=
        Subgroup.inv_mem _ hsS
      have h := hWN s⁻¹ hsInv (s * y * s⁻¹) hy
      simpa [mul_assoc] using h
  have hzpN : Subgroup.zpowers s ≤ Subgroup.normalizer W.toSubgroup :=
    Subgroup.zpowers_le.mpr hsN
  have hxK : x ∈ K := hfield hx
  change x ∈ (K : Set G) at hxK
  rw [show (K : Set G) =
      (Subgroup.zpowers s : Set G) * (W.toSubgroup : Set G) from
        Subgroup.coe_mul_of_left_le_normalizer_right _ _ hzpN] at hxK
  obtain ⟨z, hz, w, hw, hzw⟩ := hxK
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, w, hw, ?_⟩
  change s ^ k = z at hk
  exact (congrArg (fun t : G => t * w) hk).trans hzw


/-- The preceding representatives give the cyclic quotient needed by
finite unit cohomology. -/
theorem actual_powerStage_quotient_generated
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (T W : OpenSubgroup G)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom T ≤ W.toSubgroup)
    (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ T)
    (n : ℕ) (hn : n ≠ 0)
    (hds : D.degree.toMonoidHom s =
      Multiplicative.ofAdd (n : ZP P))
    (hWN : ∀ g ∈
      frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds,
      ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hWS : W ≤ frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds)
    [hWnormal : (W.toSubgroup.subgroupOf
      (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup).Normal] :
    Subgroup.zpowers
      (QuotientGroup.mk
        (⟨s, mem_frobeniusFixedOpenSubgroup_generator
          D.degree.toMonoidHom hd_cont hd_surj T s q hq hsq n hn hds⟩ :
          frobeniusFixedOpenSubgroup D.degree.toMonoidHom
            hd_cont hd_surj T s q hq hsq n hn hds) :
        (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
          hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup ⧸
          W.toSubgroup.subgroupOf
            (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
              hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup) = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  induction z using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨k, w, hw, hk⟩ :=
      actual_powerStage_power_representative D hd_cont hd_surj T W hIW
        s q hq hsq n hn hds hWN x.1 x.2
    let t : frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds :=
      ⟨s, mem_frobeniusFixedOpenSubgroup_generator
        D.degree.toMonoidHom hd_cont hd_surj T s q hq hsq n hn hds⟩
    have he : (QuotientGroup.mk (t ^ k) :
        (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
          hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup ⧸
          W.toSubgroup.subgroupOf
            (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
              hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup) =
        QuotientGroup.mk x := by
      apply QuotientGroup.eq.mpr
      change (s ^ k)⁻¹ * x.1 ∈ W
      rw [← hk]
      simpa only [inv_mul_cancel_left] using hw
    rw [← he]
    change (QuotientGroup.mk' _ (t ^ k)) ∈ _
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k


/-- The actual power stage modulo its intersection with a normal lower
field is cyclic, with the Frobenius power as generator. -/
theorem actual_powerStage_inter_lower_cyclic
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (H T : OpenSubgroup G) (hTH : T ≤ H)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (s : G) (hsH : s ∈ H)
    (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ T)
    (n : ℕ) (hn : n ≠ 0)
    (hds : D.degree.toMonoidHom s =
      Multiplicative.ofAdd (n : ZP P))
    (hSH : frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds ≤ H)
    [hRnormal : ((frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds ⊓ T).toSubgroup.subgroupOf
      (frobeniusFixedOpenSubgroup D.degree.toMonoidHom
        hd_cont hd_surj T s q hq hsq n hn hds).toSubgroup).Normal] :
    let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj T s q hq hsq n hn hds
    let R := S ⊓ T
    Subgroup.zpowers
      (QuotientGroup.mk
        (⟨s, mem_frobeniusFixedOpenSubgroup_generator
          D.degree.toMonoidHom hd_cont hd_surj T s q hq hsq n hn hds⟩ :
          S) : S.toSubgroup ⧸ R.toSubgroup.subgroupOf S.toSubgroup) = ⊤ := by
  let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom
    hd_cont hd_surj T s q hq hsq n hn hds
  let R := S ⊓ T
  have hIR : unramifiedSubgroup D.degree.toMonoidHom T ≤ R.toSubgroup := by
    intro x hx
    exact ⟨lowerInertia_le_frobeniusFixedOpenSubgroup
      D.degree.toMonoidHom hd_cont hd_surj T s q hq hsq n hn hds hx,
      hx.1⟩
  have hRS : R ≤ S := inf_le_left
  have hRN : ∀ g ∈ S, ∀ x ∈ R, g * x * g⁻¹ ∈ R := by
    intro g hg x hx
    have hgs : g ∈ S := hg
    have hgt : g ∈ H := hSH hg
    exact ⟨S.toSubgroup.mul_mem
      (S.toSubgroup.mul_mem hgs hx.1) (S.toSubgroup.inv_mem hgs),
      hTN g hgt x hx.2⟩
  exact actual_powerStage_quotient_generated D hd_cont hd_surj T R
    hIR s q hq hsq n hn hds hRN hRS


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301CorrectedTowerNormIdentity.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Norm commutes with a finite Frobenius orbit product in a normal tower. -/
theorem actual_openNorm_normalTower_powerProduct
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (n : ℕ) (a : Fixed (A := A) T) :
    openNorm T S hTS
      (actualPowerProduct
        (actualFixedAction H T (hTS.trans hSH) hTN φ) n a) =
      actualPowerProduct
        (actualFixedAction H S hSH hSN φ) n
        (openNorm T S hTS a) := by
  let fT : Fixed (A := A) T →* Fixed (A := A) T :=
    actualFixedAction H T (hTS.trans hSH) hTN φ
  let fS : Fixed (A := A) S →* Fixed (A := A) S :=
    actualFixedAction H S hSH hSN φ
  have hiter (m : ℕ) (b : Fixed (A := A) T) :
      openNorm T S hTS (fT^[m] b) = fS^[m] (openNorm T S hTS b) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          actual_openNorm_normalTower_equivariant H S T hSH hTS hSN hTN φ,
          ih]
  induction n with
  | zero => simp [actualPowerProduct]
  | succ n ih =>
      rw [actualPowerProduct_succ, actualPowerProduct_succ, map_mul, ih]
      exact congrArg (fun z => _ * z) (hiter n a)

/-- The correction term becomes a Frobenius orbit product after norming
the lower corrected unit to the upper stage. -/
theorem actual_correctedTower_norm_identity
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (n : ℕ)
    (uBar y w : Fixed (A := A) T) (u : Fixed (A := A) S)
    (huBar : openNorm T S hTS uBar = u)
    (hw : w = uBar *
      (actualPowerProduct
        (actualFixedAction H T (hTS.trans hSH) hTN φ) n y)⁻¹) :
    openNorm T S hTS w = u *
      (actualPowerProduct
        (actualFixedAction H S hSH hSN φ) n
        (openNorm T S hTS y))⁻¹ := by
  rw [hw, map_mul, map_inv, huBar]
  rw [actual_openNorm_normalTower_powerProduct H S T hSH hTS hSN hTN]

/-- The corrected lower unit's upper norm differs from the original
upper-stage norm by an exact power of the auxiliary unit's upper norm. -/
theorem actual_correctedTower_upperNorm_identity
    (H S T : OpenSubgroup G) (hSH : S ≤ H) (hTS : T ≤ S)
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (φ : H) (n : ℕ)
    (uBar y w : Fixed (A := A) T) (u : Fixed (A := A) S)
    (huBar : openNorm T S hTS uBar = u)
    (hw : w = uBar *
      (actualPowerProduct
        (actualFixedAction H T (hTS.trans hSH) hTN φ) n y)⁻¹) :
    openNorm T H (hTS.trans hSH) w =
      openNorm S H hSH u *
        (openNorm T H (hTS.trans hSH) y)⁻¹ ^ n := by
  rw [← actual_openNorm_trans_apply T S H hTS hSH w]
  rw [actual_correctedTower_norm_identity H S T hSH hTS hSN hTN φ n
    uBar y w u huBar hw, map_mul, map_inv]
  rw [actual_openNorm_powerProduct H S hSH hSN φ n,
    actual_openNorm_trans_apply T S H hTS hSH y]
  rw [inv_pow]


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301FiniteEndpointFactorization.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The final finite endpoint reduces to an exact factorization by a deep
unit norm and a power of an upper fixed unit. -/
theorem actual_finiteEndpoint_factorization
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (S M H : OpenSubgroup G) (hSM : S ≤ M) (hMH : M ≤ H)
    (u : actualFiniteUnitSubgroup hd_surj v H)
    (x : actualFiniteUnitSubgroup hd_surj v S)
    (z : actualFiniteUnitSubgroup hd_surj v H)
    (hfactor : u.1 = openNorm S H (hSM.trans hMH) x.1 *
      z.1 ^ (M.toSubgroup.subgroupOf H.toSubgroup).index) :
    u ∈ (actualFiniteUnitNorm hd_surj v H M hMH).range := by
  exact actualFiniteUnitNorm_mem_of_deepNorm_mul_fixedPower
    hd_surj v S M H hSM hMH x z u hfactor


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301ConcreteSaturationRatio.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The concrete three-prime ratio is an undivided open norm to the
inertia saturation of a normal corrected stage. -/
theorem DworkFiniteLift.exists_saturatedOpenNorm_ratio
    {D : DegreeData G (ZP P)} {H L : OpenSubgroup G} {hLH : L ≤ H}
    [hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    {q₁ q₂ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup}
    (F₁ : DworkFiniteLift D H L hLH q₁)
    (F₂ : DworkFiniteLift D H L hLH q₂)
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hsupport : HasPrimeSupport P
      (L.toSubgroup.subgroupOf H.toSubgroup).index)
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (φ : H) (hφ : D.normalizedDegree H φ =
      Multiplicative.ofAdd (1 : ZP P)) :
    ∃ (W U : OpenSubgroup G) (hWU : W ≤ U)
      (u : Fixed (A := A) W), U ≤ H ∧
      (U.toSubgroup.subgroupOf H.toSubgroup).Normal ∧
      v.normalizedHom hd_surj W u = 1 ∧
      U.toSubgroup =
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup ∧
      U.toSubgroup ≤
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup ∧
      U.toSubgroup ⊓ L.toSubgroup = W.toSubgroup ∧
      U.toSubgroup ⊔ L.toSubgroup =
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup ∧
      v.normalizedHom hd_surj U (openNorm W U hWU u) = 1 ∧
      ((openNorm W U hWU u : Fixed (A := A) U) : A) =
        (((openNorm ((F₁.mul F₂).fixedField hd_cont hd_surj) H
          ((F₁.mul F₂).fixedField_le hd_cont hd_surj)
          ((F₁.mul F₂).targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A)⁻¹ *
        (((openNorm (F₁.fixedField hd_cont hd_surj) H
          (F₁.fixedField_le hd_cont hd_surj)
          (F₁.targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A) *
        ((openNorm (F₂.fixedField hd_cont hd_surj) H
          (F₂.fixedField_le hd_cont hd_surj)
          (F₂.targetPrime hd_cont hd_surj v) :
          Fixed (A := A) H) : A))) := by
  obtain ⟨W, hWH, hWL, hIW, hnormal, u, τ, c,
    hu, hc, hτ, heq, hratio⟩ :=
    F₁.exists_conjugatedNormFinCorrection F₂ hd_cont hd_surj
      hsupport v φ hφ
  let U : OpenSubgroup G :=
    ⟨unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup,
      Subgroup.isOpen_mono le_sup_right W.isOpen⟩
  have hWU : W ≤ U := by
    intro x hx
    exact (show W.toSubgroup ≤ U.toSubgroup from
      (le_sup_right : W.toSubgroup ≤
        unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup)) hx
  have hUH : U ≤ H := by
    intro x hx
    exact (sup_le
      (inf_le_left : unramifiedSubgroup D.degree.toMonoidHom H ≤ H.toSubgroup)
      hWH) hx
  have hsat := actual_unramifiedNorm_eq_saturationNorm
    D.degree.toMonoidHom hLH hWL hIW hnormal
    (show U.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup from rfl)
    hWU u
  have hUN : (U.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    actual_openSaturation_normal D.degree.toMonoidHom
      H W U hWH hnormal rfl
  have huU : v.normalizedHom hd_surj U (openNorm W U hWU u) = 1 := by
    have h : (actualFiniteUnitNorm hd_surj v U W hWU
      ⟨u, hu⟩).1 = openNorm W U hWU u := rfl
    rw [← h]
    exact (actualFiniteUnitNorm hd_surj v U W hWU ⟨u, hu⟩).2
  have hUL : U.toSubgroup ≤
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup :=
    actual_openSaturation_le_lowerHull D.degree.toMonoidHom
      H L W U hWL rfl
  have hIU : unramifiedSubgroup D.degree.toMonoidHom H ≤
      Subgroup.normalizer W.toSubgroup := by
    intro g hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    constructor
    · exact hnormal g hg.1 x
    · intro hx
      have hgInv : g⁻¹ ∈ H := H.inv_mem hg.1
      have h := hnormal g⁻¹ hgInv (g * x * g⁻¹) hx
      convert h using 1 <;> group
  have hULinf : U.toSubgroup ⊓ L.toSubgroup = W.toSubgroup :=
    actual_openSaturation_inf_lower D.degree.toMonoidHom
      H L W U hWL hIW hIU rfl
  have hULsup : U.toSubgroup ⊔ L.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ L.toSubgroup :=
    actual_openSaturation_sup_lower D.degree.toMonoidHom
      H L W U hWL rfl
  refine ⟨W, U, hWU, u, hUH, hUN, hu, ?_, hUL, hULinf, hULsup, huU, ?_⟩
  · rfl
  · exact hsat.symm.trans hratio


end Neukirch_ANT_IV_5_Ex2.Parameterized

end

/- Inlined from .workspace/tmp/NT0301SaturationDegreeImage.lean. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

open LeanNTBench.ClassField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

/-- Saturating a stage by upper inertia does not change its normalized
degree image. -/
theorem actual_openSaturation_degreeImage
    (D : DegreeData G (ZP P)) (H W U : OpenSubgroup G)
    (hWH : W ≤ H) (hUH : U ≤ H)
    (hU : U.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup) :
    actualNormalizedDegreeImage D H U hUH =
      actualNormalizedDegreeImage D H W hWH := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := ha
    have hI : (unramifiedSubgroup D.degree.toMonoidHom H).subgroupOf
        H.toSubgroup ≤ (D.normalizedDegree H).ker := by
      rw [D.normalizedDegree_ker H]
      intro y hy
      exact hy.2
    have hUsub : U.toSubgroup.subgroupOf H.toSubgroup =
        (unramifiedSubgroup D.degree.toMonoidHom H).subgroupOf
          H.toSubgroup ⊔ W.toSubgroup.subgroupOf H.toSubgroup := by
      rw [hU]
      exact Subgroup.subgroupOf_sup inf_le_left hWH
    rw [hUsub] at hx
    have hmap :
        (((unramifiedSubgroup D.degree.toMonoidHom H).subgroupOf
          H.toSubgroup ⊔ W.toSubgroup.subgroupOf H.toSubgroup).map
          (D.normalizedDegree H).toMonoidHom) =
        (W.toSubgroup.subgroupOf H.toSubgroup).map
          (D.normalizedDegree H).toMonoidHom := by
      rw [Subgroup.map_sup]
      have hbot : ((unramifiedSubgroup D.degree.toMonoidHom H).subgroupOf
          H.toSubgroup).map (D.normalizedDegree H).toMonoidHom = ⊥ :=
        (Subgroup.map_eq_bot_iff _).mpr hI
      rw [hbot, bot_sup_eq]
    change (D.normalizedDegree H).toMonoidHom x ∈
      (W.toSubgroup.subgroupOf H.toSubgroup).map
        (D.normalizedDegree H).toMonoidHom
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  · apply Subgroup.map_mono
    intro x hx
    exact (show W.toSubgroup ≤ U.toSubgroup from by
      rw [hU]
      exact le_sup_right) hx

/-- The residual Frobenius orbit index of a saturated stage is exactly
the degree-image index of the original corrected stage. -/
theorem actual_openSaturation_degreeIndex
    (D : DegreeData G (ZP P)) (H W U : OpenSubgroup G)
    (hWH : W ≤ H) (hUH : U ≤ H)
    (hU : U.toSubgroup =
      unramifiedSubgroup D.degree.toMonoidHom H ⊔ W.toSubgroup) :
    (actualNormalizedDegreeImage D H U hUH).index =
      (actualNormalizedDegreeImage D H W hWH).index := by
  rw [actual_openSaturation_degreeImage D H W U hWH hUH hU]


end Neukirch_ANT_IV_5_Ex2.Parameterized


end

end

/- Standalone component: NT0301UndividedDescent20261021. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

/-- The inertia norm evaluated on a finite stage containing lower inertia. -/
def stageInertiaNorm (d : G →* Multiplicative (ZP P))
    (H L W : OpenSubgroup G) (hLH : L ≤ H)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup) :
    Fixed (A := A) W →* fixedSubgroup G A (unramifiedSubgroup d H) :=
  (unramifiedNorm d L H hLH).comp
    { toFun := fun a => ⟨a.1, fun i => a.2 ⟨i.1, hIW i.2⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

@[simp] theorem stageInertiaNorm_coe_inclusion
    (d : G →* Multiplicative (ZP P))
    (H L W V : OpenSubgroup G) (hLH : L ≤ H) (hVW : V ≤ W)
    (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hIV : unramifiedSubgroup d L ≤ V.toSubgroup)
    (a : Fixed (A := A) W) :
    stageInertiaNorm d H L V hLH hIV (actualFixedInclusion V W hVW a) =
      stageInertiaNorm d H L W hLH hIW a := rfl

theorem stageInertiaNorm_action
    (d : G →* Multiplicative (ZP P))
    (H L W : OpenSubgroup G) (hLH : L ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWH : W ≤ H) (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (a : Fixed (A := A) W) :
    ((stageInertiaNorm d H L W hLH hIW
      (actualFixedAction H W hWH hWN g a)) : A) =
      g.1 • ((stageInertiaNorm d H L W hLH hIW a) : A) := by
  obtain ⟨a', ha', hNa'⟩ := actual_unramifiedNorm_equivariant
    d H L hLH g
    (⟨a.1, fun j => a.2 ⟨j.1, hIW j.2⟩⟩ :
      fixedSubgroup G A (unramifiedSubgroup d L))
  have heq : a' =
      (⟨(actualFixedAction H W hWH hWN g a).1,
        fun j => (actualFixedAction H W hWH hWN g a).2
          ⟨j.1, hIW j.2⟩⟩ :
      fixedSubgroup G A (unramifiedSubgroup d L)) := by
    apply Subtype.ext
    exact ha'
  rw [heq] at hNa'
  exact hNa'

theorem stageInertiaNorm_iterate
    (d : G →* Multiplicative (ZP P))
    (H L W : OpenSubgroup G) (hLH : L ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWH : W ≤ H) (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (a : Fixed (A := A) W) (i : ℕ) :
    ((stageInertiaNorm d H L W hLH hIW
      ((actualFixedAction H W hWH hWN g : Fixed (A := A) W →
        Fixed (A := A) W)^[i] a)) : A) =
      g.1 ^ i • ((stageInertiaNorm d H L W hLH hIW a) : A) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', stageInertiaNorm_action, ih,
      pow_succ', mul_smul]

theorem stageInertiaNorm_powerProduct
    (d : G →* Multiplicative (ZP P))
    (H L W : OpenSubgroup G) (hLH : L ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWH : W ≤ H) (hIW : unramifiedSubgroup d L ≤ W.toSubgroup)
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (g : H) (a : Fixed (A := A) W) (n : ℕ) :
    ((stageInertiaNorm d H L W hLH hIW
      (actualPowerProduct (actualFixedAction H W hWH hWN g) n a)) : A) =
      ∏ i ∈ Finset.range n,
        g.1 ^ i • ((stageInertiaNorm d H L W hLH hIW a) : A) := by
  unfold actualPowerProduct
  rw [map_prod, Subgroup.val_finset_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact stageInertiaNorm_iterate d H L W hLH hWH hIW hWN g a i

theorem stageInertiaNorm_cyclicNorm_of_fixed
    (d : G →* Multiplicative (ZP P))
    (H L S T : OpenSubgroup G) (hLH : L ≤ H) (hSH : S ≤ H) (hTS : T ≤ S)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    [hTN' : (T.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (hIS : unramifiedSubgroup d L ≤ S.toSubgroup)
    (hIT : unramifiedSubgroup d L ≤ T.toSubgroup)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (g : S) (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (w : Fixed (A := A) T) (z : Fixed (A := A) H)
    (hz : ((stageInertiaNorm d H L T hLH hIT w) : A) = (z : A)) :
    ((stageInertiaNorm d H L S hLH hIS (openNorm T S hTS w)) : A) =
      (z : A) ^ orderOf (QuotientGroup.mk g :
        S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) := by
  have he := actual_openNorm_cyclicOrbit_powerProduct S T hTS
    (fun a ha b hb => hTN a (hSH ha) b hb) g w hgen
  have he' : actualFixedInclusion T S hTS (openNorm T S hTS w) =
      actualPowerProduct
        (actualFixedAction H T (hTS.trans hSH) hTN ⟨g.1, hSH g.2⟩)
        (orderOf (QuotientGroup.mk g :
          S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup)) w := he
  have h := congrArg (fun a =>
    ((stageInertiaNorm d H L T hLH hIT a) : A)) he'
  dsimp only at h
  change ((stageInertiaNorm d H L S hLH hIS (openNorm T S hTS w)) : A) = _ at h
  rw [stageInertiaNorm_powerProduct] at h
  rw [h]
  simp_rw [hz]
  have hf (i : ℕ) : (g.1 : G) ^ i • (z : A) = (z : A) :=
    z.2 ⟨g.1 ^ i, H.pow_mem (hSH g.2) i⟩
  simp only [hf, Finset.prod_const, Finset.card_range]

set_option maxHeartbeats 1200000 in
/-- Undivided norm descent along a finite Frobenius power tower. -/
theorem actual_undivided_normDescent_of_powerTower
    (D : DegreeData G (ZP P)) (hd_surj : Function.Surjective D.degree)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (H L S T : OpenSubgroup G) (hLH : L ≤ H) (hSL : S ≤ L) (hTS : T ≤ S)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    [hTN' : (T.toSubgroup.subgroupOf S.toSubgroup).Normal]
    (hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T)
    (hIS : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup)
    (hIT : unramifiedSubgroup D.degree.toMonoidHom L ≤ T.toSubgroup)
    (hunram : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ T.toSubgroup)
    (g : S) (hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤)
    (φ : H) (hφ : D.normalizedDegree H φ = Multiplicative.ofAdd (1 : ZP P))
    (n : ℕ)
    (hpower : ∀ a : Fixed (A := A) T,
      actualFixedAction S T hTS (fun z hz x hx => hTN z ((hSL.trans hLH) hz) x hx)
        g a = (actualFixedAction H T (hTS.trans (hSL.trans hLH)) hTN φ :
          Fixed (A := A) T → Fixed (A := A) T)^[n] a)
    (horder : orderOf (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = n)
    (hdegree : (actualNormalizedDegreeImage D H S (hSL.trans hLH)).index = n)
    (hdiv : (L.toSubgroup.subgroupOf H.toSubgroup).index ∣ n)
    (u : Fixed (A := A) S) (τ : Fin 3 → H) (c : Fin 3 → Fixed (A := A) S)
    (hu : v.normalizedHom hd_surj S u = 1)
    (hcunit : ∀ i, v.normalizedHom hd_surj S (c i) = 1)
    (hτ : ∀ i, (τ i).1 ∈ unramifiedSubgroup D.degree.toMonoidHom H)
    (hstar : actualFixedAction H S (hSL.trans hLH) hSN φ u * u⁻¹ =
      ∏ i, actualFixedAction H S (hSL.trans hLH) hSN (τ i) (c i) * (c i)⁻¹)
    (a : Fixed (A := A) H)
    (ha : ((stageInertiaNorm D.degree.toMonoidHom H L S hLH hIS u) : A) = (a : A)) :
    a ∈ (openNorm L H hLH).range := by
  let hSH := hSL.trans hLH
  let hTH := hTS.trans hSH
  obtain ⟨uBar, cBar, y, huBar, hcBar, hy, hnorm, hcnorm, hdelta⟩ :=
    actual_finiteCyclicCorrection_lift D hd_surj v hc H S T hSH hTS
      hSN hTN hunram g hgen φ τ u c hu hcunit hstar
  let w := uBar * (actualPowerProduct (actualFixedAction H T hTH hTN φ) n y)⁻¹
  have hstarW : actualFixedAction H T hTH hTN φ w * w⁻¹ =
      ∏ i, actualFixedAction H T hTH hTN (τ i) (cBar i) * (cBar i)⁻¹ :=
    actual_finiteCorrectedEquation_fixedStage H S T hSH hTS hTN
      φ g n τ uBar y cBar hpower hdelta
  let Nw := stageInertiaNorm D.degree.toMonoidHom H L T hLH hIT w
  have hfix : φ.1 • (Nw : A) = (Nw : A) :=
    actual_unramifiedNorm_fixed_of_correctionEquation D.degree.toMonoidHom
      H L hLH T hTH hIT hTN φ w τ cBar hτ hstarW
  obtain ⟨z, hz⟩ := actual_fixedUpper_of_normalizedFrobenius D hmodule H φ hφ Nw hfix
  have hcyc := stageInertiaNorm_cyclicNorm_of_fixed D.degree.toMonoidHom
    H L S T hLH hSH hTS hIS hIT hTN g hgen w z hz.symm
  rw [horder] at hcyc
  let yS := openNorm T S hTS y
  have hwNorm := actual_correctedTower_norm_identity H S T hSH hTS hSN hTN
    φ n uBar y w u hnorm rfl
  have hnormA := congrArg (fun b =>
    ((stageInertiaNorm D.degree.toMonoidHom H L S hLH hIS b) : A)) hwNorm
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at hnormA
  rw [stageInertiaNorm_powerProduct, ha] at hnormA
  have hgeneral := actual_openNorm_eq_frobeniusOrbit_unramifiedNorm D H L S
    hLH hSL hIS φ hφ yS
  dsimp only at hgeneral
  rw [hdegree] at hgeneral
  have hrelation : a = openNorm S H hSH yS * z ^ n := by
    apply Subtype.ext
    change (a : A) = ((openNorm S H hSH yS : Fixed (A := A) H) : A) * (z : A) ^ n
    have hnormA' : (z : A) ^ n = (a : A) *
      (((openNorm S H hSH yS : Fixed (A := A) H) : A))⁻¹ := by
      rw [← hcyc, hnormA]
      exact congrArg (fun b : A => (a : A) * b⁻¹) hgeneral.symm
    rw [hnormA']
    simp [mul_comm, mul_left_comm, mul_assoc]
  obtain ⟨k, hk⟩ := hdiv
  let zL := actualFixedInclusion L H hLH z
  refine ⟨openNorm S L hSL yS * zL ^ k, ?_⟩
  have hzNorm : openNorm L H hLH zL = z ^ (L.toSubgroup.subgroupOf H.toSubgroup).index :=
    actual_openNorm_fixed_power H L hLH z
  rw [map_mul, map_pow, actual_openNorm_trans_apply S L H hSL hLH,
    hzNorm, ← pow_mul, ← hk]
  exact hrelation.symm

end
end Neukirch_ANT_IV_5_Ex2.Parameterized
end

/- Standalone component: NT0301ExactPowerTower20261021. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField
noncomputable section
theorem supportedMultiple_dvd_integral20261021
    (P : Set Nat.Primes) (q : ℕ) (hq : q ≠ 0)
    (hsupport : HasPrimeSupport P q) (z : ℤ)
    (hz : (z : ZP P) ∈ Set.range (fun w : ZP P => q • w)) :
    (q : ℤ) ∣ z := by
  obtain ⟨w, hw⟩ := hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hqfactor : q.factorization ≤ z.natAbs.factorization := by
    apply Finsupp.le_def.mpr
    intro p
    by_cases hp : p.Prime
    · by_cases hpq : p ∣ q
      · obtain ⟨r, hrP, hr⟩ := hsupport p hp hpq
        subst p
        have hpowq : (r : ℕ) ^ q.factorization (r : ℕ) ∣ q := Nat.ordProj_dvd q r
        have hcoord : (z : ℤ_[r.1]) = (q : ℤ_[r.1]) * w ⟨r, hrP⟩ := by
          have h := congrFun hw ⟨r, hrP⟩
          simpa [nsmul_eq_mul] using h.symm
        have hpowcast : (r.1 : ℤ_[r.1]) ^ q.factorization r.1 ∣ (z : ℤ_[r.1]) := by
          have hpowintq : ((r.1 : ℕ) ^ q.factorization r.1 : ℤ) ∣ (q : ℤ) :=
            by exact_mod_cast hpowq
          have hpowpadicq : ((r.1 : ℕ) ^ q.factorization r.1 : ℤ_[r.1]) ∣
              (q : ℤ_[r.1]) :=
            by simpa using map_dvd (Int.castRingHom ℤ_[r.1]) hpowintq
          rw [hcoord]
          simpa only [Nat.cast_pow] using dvd_mul_of_dvd_left hpowpadicq _
        have hpowint : (r.1 : ℤ) ^ q.factorization r.1 ∣ z := by
          exact (PadicInt.pow_p_dvd_int_iff _ _).mp (by simpa using hpowcast)
        have hpownat : r.1 ^ q.factorization r.1 ∣ z.natAbs := by
          exact (Int.natCast_dvd).mp (by simpa using hpowint)
        exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz0)).mp hpownat
      · simp [Nat.factorization_eq_zero_of_not_dvd hpq]
    · simp [Nat.factorization_eq_zero_of_not_prime q hp]
  have hdiv : q ∣ z.natAbs :=
    (Nat.factorization_le_iff_dvd hq (Int.natAbs_ne_zero.mpr hz0)).mp hqfactor
  exact (Int.natCast_dvd).mpr hdiv


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Set Nat.Primes}

set_option maxHeartbeats 800000 in
/-- Positive power stages have their exact expected residue index when
all primes in the exponent belong to P. -/
theorem powerStage_exactDegreeIndex20261021
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    (φ : H) (hφ : D.normalizedDegree H φ = Multiplicative.ofAdd (1 : ZP P))
    (n : ℕ) (hn : n ≠ 0)
    (hsupport : HasPrimeSupport P (n * D.residueDegree H.toSubgroup))
    (q : ℕ) (hq : q ≠ 0) (hsq : ((φ : G) ^ n) ^ q ∈ L)
    (hds : D.degree.toMonoidHom ((φ : G) ^ n) =
      Multiplicative.ofAdd ((n * D.residueDegree H.toSubgroup : ℕ) : ZP P)) :
    let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj
      L ((φ : G) ^ n) q hq hsq (n * D.residueDegree H.toSubgroup)
      (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) hds
    ∀ hSH : S ≤ H, (actualNormalizedDegreeImage D H S hSH).index = n := by
  intro S hSH
  let m := n * D.residueDegree H.toSubgroup
  have hm : m ≠ 0 := mul_ne_zero hn (D.residueDegree_open_ne_zero H)
  let B : Subgroup (Multiplicative (ZP P)) :=
    (nsmulAddMonoidHom (α := ZP P) m).range.toSubgroup
  have hBclosed : IsClosed (B : Set (Multiplicative (ZP P))) := by
    have hclosed : IsClosed (Set.range (fun x : ZP P => m • x)) :=
      (continuous_nsmul m).isClosedMap.isClosed_range
    exact hclosed.preimage (continuous_id : Continuous (fun x : Multiplicative (ZP P) => x.toAdd))
  have hSdegree : S.toSubgroup ≤ B.comap D.degree.toMonoidHom := by
    apply Subgroup.topologicalClosure_minimal
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        change (D.degree ((φ : G) ^ n)).toAdd ∈
          (nsmulAddMonoidHom (α := ZP P) m).range
        have hds' : D.degree ((φ : G) ^ n) = _ := hds
        rw [hds']
        exact ⟨1, by ext p; simp [m]⟩
      · intro x hx
        change (D.degree x).toAdd ∈ (nsmulAddMonoidHom (α := ZP P) m).range
        have hd : D.degree x = 1 := hx.2
        rw [hd]
        exact AddSubgroup.zero_mem _
    · exact hBclosed.preimage hd_cont
  let K := actualNormalizedDegreeImage D H S hSH
  letI : K.Normal := inferInstance
  letI : Finite ((Multiplicative (ZP P)) ⧸ K) :=
    actualNormalizedDegreeImage_finite D H S hSH
  have horder := actualNormalizedDegreeImage_frobenius_order D H S hSH φ hφ
  have hsS : ((φ : G) ^ n) ∈ S :=
    mem_frobeniusFixedOpenSubgroup_generator D.degree.toMonoidHom
      hd_cont hd_surj L ((φ : G) ^ n) q hq hsq m hm hds
  have hkn : (D.normalizedDegree H φ) ^ n ∈ K := by
    exact ⟨φ ^ n, hsS, map_pow _ _ _⟩
  have hdiv : K.index ∣ n := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (by
      change (QuotientGroup.mk' K (D.normalizedDegree H φ)) ^ n = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hkn)
  have hdiag : (D.normalizedDegree H φ) ^ K.index ∈ K := K.pow_index_mem _
  obtain ⟨x, hx, hxdeg⟩ := hdiag
  change D.normalizedDegree H x = _ at hxdeg
  have hxraw : D.degree x.1 =
      Multiplicative.ofAdd ((K.index * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
    have h := D.residueDegree_nsmul_normalizedDegree H x
    rw [hxdeg, hφ] at h
    apply Multiplicative.ext
    rw [← h]
    ext p
    simp [mul_comm]
  have hmem : ((K.index * D.residueDegree H.toSubgroup : ℕ) : ZP P) ∈
      Set.range (fun z : ZP P => m • z) := by
    have hxB := hSdegree hx
    change (D.degree x.1).toAdd ∈
      (nsmulAddMonoidHom (α := ZP P) m).range at hxB
    have hxraw' : D.degree x.1 = _ := hxraw
    simpa only [hxraw'] using hxB
  have hdvd := supportedMultiple_dvd_integral20261021 P m hm hsupport
    ((K.index * D.residueDegree H.toSubgroup : ℕ) : ℤ) (by exact_mod_cast hmem)
  have hdvdNat : m ∣ K.index * D.residueDegree H.toSubgroup := by exact_mod_cast hdvd
  have hnK : n ∣ K.index :=
    (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (D.residueDegree_open_ne_zero H))).mp hdvdNat
  exact Nat.dvd_antisymm hdiv hnK

end
end Neukirch_ANT_IV_5_Ex2.Parameterized
end

/- Standalone component: NT0301TowerConstructor20261021. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

structure DescentPowerTower20261021
    (D : DegreeData G (ZP P)) (H L W : OpenSubgroup G) (hLH : L ≤ H)
    (hWL : W ≤ L) (φ : H) where
  S : OpenSubgroup G
  T : OpenSubgroup G
  hSW : S ≤ W
  hTS : T ≤ S
  hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S
  hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T
  hIS : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup
  hIT : unramifiedSubgroup D.degree.toMonoidHom L ≤ T.toSubgroup
  g : S
  hNormal : (T.toSubgroup.subgroupOf S.toSubgroup).Normal
  hgen : letI := hNormal; Subgroup.zpowers (QuotientGroup.mk g :
    S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤
  n : ℕ
  horder : letI := hNormal; orderOf (QuotientGroup.mk g :
    S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = n
  hdegree : (actualNormalizedDegreeImage D H S ((hSW.trans hWL).trans hLH)).index = n
  hdiv : (L.toSubgroup.subgroupOf H.toSubgroup).index ∣ n
  hpower : ∀ a : Fixed (A := A) T,
    actualFixedAction S T hTS (fun z hz x hx => hTN z (((hSW.trans hWL).trans hLH) hz) x hx)
      g a = (actualFixedAction H T (hTS.trans ((hSW.trans hWL).trans hLH)) hTN φ :
        Fixed (A := A) T → Fixed (A := A) T)^[n] a

set_option maxHeartbeats 1600000 in
theorem exists_descentPowerTower20261021
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (H L W : OpenSubgroup G) (hLH : L ≤ H) (hWL : W ≤ L)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal]
    (hWN : ∀ g ∈ H, ∀ x ∈ W, g * x * g⁻¹ ∈ W)
    (hIW : unramifiedSubgroup D.degree.toMonoidHom L ≤ W.toSubgroup)
    (φ : H) (hφ : D.normalizedDegree H φ = Multiplicative.ofAdd (1 : ZP P)) :
    Nonempty (DescentPowerTower20261021 (A := A) D H L W hLH hWL φ) := by
  let hWH := hWL.trans hLH
  letI : (W.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hWH).mpr (fun x g hx hg => hWN g hg x hx)
  letI : Finite (H.toSubgroup ⧸ W.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (W.isOpen.preimage continuous_subtype_val)
  let n := (W.toSubgroup.subgroupOf H.toSubgroup).index
  have hn : n ≠ 0 := (W.toSubgroup.subgroupOf H.toSubgroup).index_ne_zero_of_finite
  have hsW : (φ : G) ^ n ∈ W := (W.toSubgroup.subgroupOf H.toSubgroup).pow_index_mem φ
  have hsL : (φ : G) ^ n ∈ L := hWL hsW
  have hnn : n * n ≠ 0 := mul_ne_zero hn hn
  have htW : (φ : G) ^ (n * n) ∈ W := by
    rw [pow_mul]
    exact W.pow_mem hsW n
  have htL : (φ : G) ^ (n * n) ∈ L := hWL htW
  have hds (k : ℕ) : D.degree.toMonoidHom ((φ : G) ^ k) =
      Multiplicative.ofAdd ((k * D.residueDegree H.toSubgroup : ℕ) : ZP P) := by
    have h := D.residueDegree_nsmul_normalizedDegree H φ
    rw [hφ] at h
    change D.degree ((φ : G) ^ k) = _
    rw [map_pow]
    apply Multiplicative.ext
    change k • (D.degree φ.1).toAdd = _
    rw [← h]
    ext p
    simp [mul_comm, mul_left_comm, mul_assoc]
  let S := frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj L
    ((φ : G) ^ n) 1 Nat.one_ne_zero (L.pow_mem hsL 1)
    (n * D.residueDegree H.toSubgroup)
    (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) (hds n)
  let T := frobeniusFixedOpenSubgroup D.degree.toMonoidHom hd_cont hd_surj L
    ((φ : G) ^ (n * n)) 1 Nat.one_ne_zero (L.pow_mem htL 1)
    ((n * n) * D.residueDegree H.toSubgroup)
    (mul_ne_zero hnn (D.residueDegree_open_ne_zero H)) (hds (n * n))
  have hSW : S ≤ W := actual_frobeniusPowerStage_le D hd_cont hd_surj
    L W hIW _ hsW 1 Nat.one_ne_zero (L.pow_mem hsL 1) _
    (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) (hds n)
  have hSH := hSW.trans hWH
  have hIS : unramifiedSubgroup D.degree.toMonoidHom L ≤ S.toSubgroup :=
    lowerInertia_le_frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj L _ 1 Nat.one_ne_zero (L.pow_mem hsL 1) _
      (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) (hds n)
  have hsS : (φ : G) ^ n ∈ S := mem_frobeniusFixedOpenSubgroup_generator
    D.degree.toMonoidHom hd_cont hd_surj L _ 1 Nat.one_ne_zero (L.pow_mem hsL 1)
      _ (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) (hds n)
  have htS : (φ : G) ^ (n * n) ∈ S := by
    rw [pow_mul]
    exact S.pow_mem hsS n
  have hTS : T ≤ S := actual_frobeniusPowerStage_le D hd_cont hd_surj
    L S hIS _ htS 1 Nat.one_ne_zero (L.pow_mem htL 1) _
    (mul_ne_zero hnn (D.residueDegree_open_ne_zero H)) (hds (n * n))
  have hIT : unramifiedSubgroup D.degree.toMonoidHom L ≤ T.toSubgroup :=
    lowerInertia_le_frobeniusFixedOpenSubgroup D.degree.toMonoidHom
      hd_cont hd_surj L _ 1 Nat.one_ne_zero (L.pow_mem htL 1) _
      (mul_ne_zero hnn (D.residueDegree_open_ne_zero H)) (hds (n * n))
  have hWker : W.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.toSubgroup :=
    fun _ hx => hWL hx.1
  have hSN : ∀ g ∈ H, ∀ x ∈ S, g * x * g⁻¹ ∈ S :=
    actual_powerGeneratedStage_normal D H L W hLH hWN hWker (φ ^ n) hsW
  have hTN : ∀ g ∈ H, ∀ x ∈ T, g * x * g⁻¹ ∈ T :=
    actual_powerGeneratedStage_normal D H L W hLH hWN hWker (φ ^ (n*n)) htW
  letI : (T.toSubgroup.subgroupOf S.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hTS).mpr
      (fun x g hx hg => hTN g (hSH hg) x hx)
  let g : S := ⟨(φ : G)^n, hsS⟩
  have hgen : Subgroup.zpowers (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = ⊤ :=
    actual_powerStage_quotient_generated D hd_cont hd_surj L T hIT
      ((φ : G)^n) 1 Nat.one_ne_zero (L.pow_mem hsL 1) _
      (mul_ne_zero hn (D.residueDegree_open_ne_zero H)) (hds n)
      (fun z hz x hx => hTN z (hSH hz) x hx) hTS
  have hsupportN := relativeIndex_hasPrimeSupport hproP H W hWH
  have hsupportF : HasPrimeSupport P (D.residueDegree H.toSubgroup) := by
    intro p hp hpdvd
    exact (openSubgroup_index_hasPrimeSupport P hproP H) p hp
      (hpdvd.trans (D.subgroupImage_index_dvd H.toSubgroup))
  have hsupportMul (a b : ℕ) (ha : HasPrimeSupport P a) (hb : HasPrimeSupport P b) :
      HasPrimeSupport P (a*b) := by
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with h | h
    · exact ha p hp h
    · exact hb p hp h
  have hdegreeS : (actualNormalizedDegreeImage D H S hSH).index = n :=
    powerStage_exactDegreeIndex20261021 D hd_cont hd_surj H L hLH φ hφ n hn
      (hsupportMul _ _ hsupportN hsupportF) 1 Nat.one_ne_zero (L.pow_mem hsL 1)
      (hds n) hSH
  have hTH := hTS.trans hSH
  have hdegreeT : (actualNormalizedDegreeImage D H T hTH).index = n*n :=
    powerStage_exactDegreeIndex20261021 D hd_cont hd_surj H L hLH φ hφ (n*n) hnn
      (hsupportMul _ _ (hsupportMul _ _ hsupportN hsupportN) hsupportF)
      1 Nat.one_ne_zero (L.pow_mem htL 1) (hds (n*n)) hTH
  have hunram : S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ T.toSubgroup :=
    fun x hx => hIT ⟨hWL (hSW hx.1), hx.2⟩
  have hrelative := actual_unramified_residueDegree_tower (d := D.degree.toMonoidHom)
    S T hTS hunram
  have hsDegree := actualNormalizedDegreeImage_index_mul_residueDegree D H S hSH
  have htDegree := actualNormalizedDegreeImage_index_mul_residueDegree D H T hTH
  rw [hdegreeS] at hsDegree
  rw [hdegreeT] at htDegree
  change (T.toSubgroup.subgroupOf S.toSubgroup).index * D.residueDegree S.toSubgroup =
    D.residueDegree T.toSubgroup at hrelative
  rw [← hsDegree, ← htDegree, ← mul_assoc] at hrelative
  have hindex : (T.toSubgroup.subgroupOf S.toSubgroup).index = n := by
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn)
      (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (D.residueDegree_open_ne_zero H)) hrelative)
  have horder : orderOf (QuotientGroup.mk g :
      S.toSubgroup ⧸ T.toSubgroup.subgroupOf S.toSubgroup) = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => by rw [hgen]; trivial)]
    exact (Subgroup.index_eq_card _).symm.trans hindex
  have hdiv : (L.toSubgroup.subgroupOf H.toSubgroup).index ∣ n :=
    Subgroup.index_dvd_of_le (fun x hx => hWL hx)
  refine ⟨{
    S := S
    T := T
    hSW := hSW
    hTS := hTS
    hSN := hSN
    hTN := hTN
    hIS := hIS
    hIT := hIT
    g := g
    hNormal := inferInstance
    hgen := hgen
    n := n
    horder := horder
    hdegree := hdegreeS
    hdiv := hdiv
    hpower := ?_ }⟩
  intro a
  apply Subtype.ext
  change (φ : G)^n • (a : A) = _
  exact (actualFixedAction_iterate_coe H T hTH hTN φ n a).symm

end
end Neukirch_ANT_IV_5_Ex2.Parameterized
end

/- Standalone component: NT0301Completion20261021. -/
section

namespace Neukirch_ANT_IV_5_Ex2.Parameterized
open LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes}

set_option maxHeartbeats 1400000 in
theorem hasFiniteDworkProductLaw_unconditional20261021
    (D : DegreeData G (ZP P))
    (hd_cont : Continuous D.degree) (hd_surj : Function.Surjective D.degree)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (v : BasePValuation (A := A) P D.degree.toMonoidHom)
    (hc : UnitCohomologyVanishes D.degree.toMonoidHom (v.toPValuation hd_surj))
    (H L : OpenSubgroup G) (hLH : L ≤ H)
    [hLN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal] :
    HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v := by
  apply hasFiniteDworkProductLaw_of_normRelation
  intro q₁ q₂ F₁ F₂
  obtain ⟨φ, hφ, _⟩ := D.exists_arithmeticFrobenius H
  have hs := relativeIndex_hasPrimeSupport hproP H L hLH
  obtain ⟨W, hWH, hWL, hIW, hWN, u, τ, c, hu, hcunit, hτ, hstar, hratio⟩ :=
    F₁.exists_conjugatedNormFinCorrection F₂ hd_cont hd_surj hs v φ hφ
  obtain ⟨B⟩ := exists_descentPowerTower20261021 (A := A)
    D hd_cont hd_surj hproP H L W hLH hWL hWN hIW φ hφ
  letI := B.hNormal
  let uS := actualFixedInclusion B.S W B.hSW u
  let cS (i : Fin 3) := actualFixedInclusion B.S W B.hSW (c i)
  have huS : v.normalizedHom hd_surj B.S uS = 1 :=
    actual_normalizedHom_fixedInclusion_eq_one hd_surj v B.S W B.hSW u hu
  have hcS : ∀ i, v.normalizedHom hd_surj B.S (cS i) = 1 :=
    fun i => actual_normalizedHom_fixedInclusion_eq_one hd_surj v B.S W B.hSW (c i) (hcunit i)
  have hstarS : actualFixedAction H B.S ((B.hSW.trans hWL).trans hLH) B.hSN φ uS * uS⁻¹ =
      ∏ i, actualFixedAction H B.S ((B.hSW.trans hWL).trans hLH) B.hSN (τ i)
        (cS i) * (cS i)⁻¹ := by
    have h := congrArg (actualFixedInclusion B.S W B.hSW) hstar
    simp only [map_mul, map_inv, map_prod,
      actual_fixedAction_refinement H W B.S hWH B.hSW hWN B.hSN] at h
    exact h
  have hunram : B.S.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ B.T.toSubgroup :=
    fun x hx => B.hIT ⟨hWL (B.hSW hx.1), hx.2⟩
  exact actual_undivided_normDescent_of_powerTower D hd_surj hmodule v hc
    H L B.S B.T hLH (B.hSW.trans hWL) B.hTS B.hSN B.hTN
    B.hIS B.hIT hunram B.g B.hgen φ hφ B.n B.hpower B.horder B.hdegree B.hdiv
    uS τ cS huS hcS hτ hstarS _ hratio

end
end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2
open LeanNTBench.ClassField
open Neukirch_ANT_IV_5_Ex2.Parameterized
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

theorem statement
    (P : Set Nat.Primes)
    (d : G →* Multiplicative (ZP P)) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d)
    (hproP : ∀ N : OpenSubgroup G, N.toSubgroup.Normal →
      ∀ q : ℕ, q.Prime → q ∣ N.toSubgroup.index →
        ∃ p ∈ P, (p : Nat.Primes).1 = q)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (v : BasePValuation (A := A) P d)
    (hcohomology : UnitCohomologyVanishes d (v.toPValuation hd_surj)) :
    ∀ (H L : OpenSubgroup G) (hLH : L ≤ H),
      (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
      ∃! r : H →* (Fixed (A := A) H ⧸ (openNorm L H hLH).range),
        (∀ l : L, r ⟨l.val, hLH l.property⟩ = 1) ∧
        (∀ (σ st : H),
          (∃ n : ℕ, 0 < n ∧ d st =
            Multiplicative.ofAdd ((n * residueDegree d H : ℕ) : ZP P)) →
          (st : G) * (σ : G)⁻¹ ∈ L →
          ∀ (S : OpenSubgroup G) (hSH : S ≤ H),
            closure ((Subgroup.zpowers (st : G) ⊔
              (L.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) = (S : Set G) →
            ∀ π : Fixed (A := A) S,
              ((v.toPValuation hd_surj).valuation S π) ^ residueDegree d S = d st →
              r σ = QuotientGroup.mk (openNorm S H hSH π)) := by
  intro H L hLH hnormal
  letI : (L.toSubgroup.subgroupOf H.toSubgroup).Normal :=
    (Subgroup.normal_subgroupOf_iff hLH).mpr (fun x g hx hg => hnormal g hg x hx)
  let D := zpDegreeData P d hd_cont hd_surj
  have hmul : HasFiniteDworkProductLaw D H L hLH hd_cont hd_surj v :=
    hasFiniteDworkProductLaw_unconditional20261021 D hd_cont hd_surj
      hproP hmodule v hcohomology H L hLH
  let r := (finiteDworkHom_of_productLaw D H L hLH hd_cont hd_surj v
    hcohomology hnormal (relativeIndex_hasPrimeSupport hproP H L hLH) hmul).comp
      (QuotientGroup.mk' (L.toSubgroup.subgroupOf H.toSubgroup))
  have hr : HasActualDworkFormula d (v.toPValuation hd_surj) H L hLH r :=
    finiteDworkHom_of_productLaw_formula P d hd_cont hd_surj hproP v
      hcohomology H L hLH hnormal hmul
  refine ⟨r, hr, ?_⟩
  intro r' hr'
  exact actualDworkFormula_unique d hd_cont hd_surj v H L hLH hnormal r' r hr' hr

end Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2
end

#print axioms Neukirch_ANT_IV_5_Ex2.Sec5.IV_5_ex2.statement
