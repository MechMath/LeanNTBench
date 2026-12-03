/- @problem
id:          NT-0337
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 4.5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_4_5.lean
status:      in-review
targets:     statement_i, statement_ii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/346
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_4_5


/- ═══════════════ II.(4.5) Proposition — 𝒪 ≅ lim 𝒪/𝔭ⁿ and 𝒪* ≅ lim 𝒪*/U⁽ⁿ⁾, each iso & homeomorphism ═══════════════ -/

namespace II_4_5

open scoped Topology
open Pointwise

/-!
# Neukirch II.(4.5)

Setting (faithful to the book's §4 hypotheses): `O` is the valuation ring of a
field `K` complete with respect to a *discrete* valuation `v`.  Such a ring is,
up to isomorphism, exactly a **complete discrete valuation ring**: a discrete
valuation ring (`IsDiscreteValuationRing`) which is complete for its `𝔭`-adic
(= valuation) topology.  Its unique maximal ideal `𝔭 = maximalIdeal O` plays the
role of the book's `𝔭`, and `𝔭 ^ n` is the book's `𝔭ⁿ`.

We model:
* the topology on `O` by the `𝔭`-adic (= valuation) topology, supplied through
  `WithIdeal O` (which equips `O` with the adic `TopologicalSpace`,
  `UniformSpace` and `IsUniformAddGroup` of its preferred ideal, and makes `O`
  an `IsTopologicalRing`) together with the linking hypothesis
  `WithIdeal.i = 𝔭`;
* completeness of `K` w.r.t. `v` by topological completeness `CompleteSpace O`
  for that topology — the genuine book hypothesis (NOT `IsAdicComplete`, which
  would make bijectivity tautological);
* `lim←ₙ O/𝔭ⁿ` as the explicit inverse limit `projLim`, a subring of
  `∏ₙ O/𝔭ⁿ⁺¹` cut out by the reduction (transition) maps
  `λₙ : O/𝔭ⁿ⁺² → O/𝔭ⁿ⁺¹` (level `k` is `O/𝔭ᵏ⁺¹`; the index shift by `1`
  makes all exponents `≥ 1`, matching the book's range `n ≥ 1`);
* the inverse-limit topology: each `O/𝔭ⁿ⁺¹` discrete, product topology on the
  ambient `∏`, subspace topology on `projLim`;
* the canonical map `O → lim←ₙ O/𝔭ⁿ` induced by the reductions `O → O/𝔭ⁿ⁺¹`.

For the unit-group statement (the book's "the same is true for
`O* ⟶ lim←ₙ O*/U⁽ⁿ⁾`", carrying over BOTH "isomorphism" and "homeomorphism"):
* `Oˣ` carries the unit-group topology coming from `O`'s `𝔭`-adic topology
  (automatic from `WithIdeal O`, which makes `O` an `IsTopologicalRing`, so
  `Units.instTopologicalSpaceUnits` applies);
* the higher unit groups are `U O n = U⁽ⁿ⁾ = 1 + 𝔭ⁿ` (so `U O 0 = ⊤ = Oˣ`),
  exactly the book's indexing.  Level `k` of the unit inverse limit is
  `Oˣ/U O (k+1) = Oˣ/U⁽ᵏ⁺¹⁾ = Oˣ/(1+𝔭ᵏ⁺¹)`, mirroring the ring side's level
  `k` of `O/𝔭ᵏ⁺¹` — so both halves range over the book's index `n ≥ 1`
  (including the level `Oˣ/U⁽¹⁾ ≅ κ*`);
* each level `Oˣ ⧸ U O (n+1)` is given the discrete topology, so the inverse
  limit `projLimU` inherits the product-of-discrete subspace topology, mirroring
  the ring side.
-/

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- The maximal ideal `𝔭` of the (discrete) valuation ring `O`. -/
abbrev pp : Ideal O := IsLocalRing.maximalIdeal O

/-- The reduction (transition) map `λₙ : O/𝔭ⁿ⁺² → O/𝔭ⁿ⁺¹` of the book
(level `k` is `O/𝔭ᵏ⁺¹`, so `λₙ` connects level `n+1` to level `n`). -/
def lam (n : ℕ) : (O ⧸ (pp O) ^ (n + 1 + 1)) →+* (O ⧸ (pp O) ^ (n + 1)) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

@[simp] theorem lam_mk (n : ℕ) (x : O) :
    lam O n (Ideal.Quotient.mk ((pp O) ^ (n + 1 + 1)) x)
      = Ideal.Quotient.mk ((pp O) ^ (n + 1)) x :=
  Ideal.Quotient.factor_mk _ x

/-- The inverse limit `lim←ₙ O/𝔭ⁿ`, realised as the subring of the product
`∏ₙ O/𝔭ⁿ⁺¹` of the families compatible with the reduction maps
`λₙ(x_{n+1}) = x_n`. -/
def projLim : Subring (∀ n : ℕ, O ⧸ (pp O) ^ (n + 1)) where
  carrier := { x | ∀ n : ℕ, lam O n (x (n + 1)) = x n }
  mul_mem' {a b} ha hb := fun n => by rw [Pi.mul_apply, map_mul, ha n, hb n, Pi.mul_apply]
  one_mem' := fun n => by rw [Pi.one_apply, map_one, Pi.one_apply]
  add_mem' {a b} ha hb := fun n => by rw [Pi.add_apply, map_add, ha n, hb n, Pi.add_apply]
  zero_mem' := fun n => by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  neg_mem' {a} ha := fun n => by rw [Pi.neg_apply, map_neg, ha n, Pi.neg_apply]

/-- The canonical ring homomorphism `O → ∏ₙ O/𝔭ⁿ⁺¹`. -/
def toProd : O →+* (∀ n : ℕ, O ⧸ (pp O) ^ (n + 1)) :=
  Pi.ringHom (fun n => Ideal.Quotient.mk ((pp O) ^ (n + 1)))

@[simp] theorem toProd_apply (x : O) (n : ℕ) :
    toProd O x n = Ideal.Quotient.mk ((pp O) ^ (n + 1)) x := rfl

/-- The canonical map `O → lim←ₙ O/𝔭ⁿ` of the book: the reduction maps
`O → O/𝔭ⁿ⁺¹` are compatible with the `λₙ`, hence land in `projLim`. -/
def canon : O →+* projLim O :=
  (toProd O).codRestrict (projLim O) (fun x n => by rw [toProd_apply, toProd_apply, lam_mk])

/-- Each finite level `O/𝔭ⁿ⁺¹` carries the discrete topology. -/
local instance instTopQuot (n : ℕ) : TopologicalSpace (O ⧸ (pp O) ^ (n + 1)) := ⊥

/-- Statement (i): the canonical mapping `O ⟶ lim←ₙ O/𝔭ⁿ` is an isomorphism
(of rings) AND a homeomorphism.  We assert that the canonical map is bijective
(a ring isomorphism), together with bicontinuity for the valuation (adic)
topology on `O` (supplied by `WithIdeal O` with `WithIdeal.i = 𝔭`) and the
inverse-limit topology on `lim←ₙ O/𝔭ⁿ` (subspace of the product of discrete
levels). -/
theorem statement_i [WithIdeal O] (hWI : (WithIdeal.i : Ideal O) = pp O)
    [CompleteSpace O] :
    Function.Bijective (canon O) ∧
      Continuous (canon O) ∧ Continuous (Function.invFun (canon O)) := by
  sorry

/-- The group `U⁽ⁿ⁾ = 1 + 𝔭ⁿ` of `n`-th higher principal units, as a subgroup of
the unit group `Oˣ`.  This uses the book's own indexing: `U O n = U⁽ⁿ⁾`, so
`U O 0 = ⊤ = Oˣ` (since `𝔭⁰ = ⊤`) and `U O 1 = U⁽¹⁾ = 1 + 𝔭`. -/
def U (n : ℕ) : Subgroup Oˣ where
  carrier := { u : Oˣ | ((u : O) - 1) ∈ (pp O) ^ n }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have h : (a : O) * b - 1 = (a : O) * ((b : O) - 1) + ((a : O) - 1) := by ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) ha
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    have hmul : (↑a⁻¹ : O) * (a : O) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have key : (↑a⁻¹ : O) - 1 = (- (↑a⁻¹ : O)) * ((a : O) - 1) := by
      have h : (- (↑a⁻¹ : O)) * ((a : O) - 1)
          = - ((↑a⁻¹ : O) * (a : O)) + (↑a⁻¹ : O) := by ring
      rw [h, hmul]; ring
    rw [key]
    exact Ideal.mul_mem_left _ _ ha

/-- `U⁽ⁿ⁾` is monotone decreasing in `n`: `U⁽ⁿ⁾ ⊆ U⁽ᵐ⁾` for `m ≤ n`. -/
theorem U_mono {m n : ℕ} (h : m ≤ n) : U O n ≤ U O m := by
  intro u hu
  have hmem : ((u : O) - 1) ∈ (pp O) ^ n := hu
  exact Ideal.pow_le_pow_right (m := m) (n := n) h hmem

/-- The transition maps `λᵤₙ : Oˣ/U⁽ⁿ⁺²⁾ → Oˣ/U⁽ⁿ⁺¹⁾` on unit quotients
(level `k` is `Oˣ/U⁽ᵏ⁺¹⁾`, so `λᵤₙ` connects level `n+1` to level `n`). -/
def lamU (n : ℕ) : (Oˣ ⧸ U O (n + 1 + 1)) →* (Oˣ ⧸ U O (n + 1)) :=
  QuotientGroup.map (U O (n + 1 + 1)) (U O (n + 1)) (MonoidHom.id Oˣ)
    (by rw [Subgroup.comap_id]; exact U_mono O (Nat.le_succ (n + 1)))

@[simp] theorem lamU_mk (n : ℕ) (u : Oˣ) :
    lamU O n (QuotientGroup.mk' (U O (n + 1 + 1)) u) = QuotientGroup.mk' (U O (n + 1)) u := by
  rw [lamU, QuotientGroup.coe_mk', QuotientGroup.coe_mk', QuotientGroup.map_mk,
    MonoidHom.id_apply]

/-- The inverse limit `lim←ₙ Oˣ/U⁽ⁿ⁾` as a subgroup of `∏ₙ Oˣ/U⁽ⁿ⁺¹⁾`
(level `k` is `Oˣ/U⁽ᵏ⁺¹⁾ = Oˣ/(1+𝔭ᵏ⁺¹)`, mirroring the ring side `O/𝔭ᵏ⁺¹`;
the index shift by `1` makes all exponents `≥ 1`, matching the book's range
`n ≥ 1` and capturing the level `Oˣ/U⁽¹⁾`). -/
def projLimU : Subgroup (∀ n : ℕ, Oˣ ⧸ U O (n + 1)) where
  carrier := { x | ∀ n : ℕ, lamU O n (x (n + 1)) = x n }
  mul_mem' {a b} ha hb := fun n => by rw [Pi.mul_apply, map_mul, ha n, hb n, Pi.mul_apply]
  one_mem' := fun n => by rw [Pi.one_apply, map_one, Pi.one_apply]
  inv_mem' {a} ha := fun n => by rw [Pi.inv_apply, map_inv, ha n, Pi.inv_apply]

/-- The canonical group homomorphism `Oˣ → lim←ₙ Oˣ/U⁽ⁿ⁾`. -/
def canonU : Oˣ →* projLimU O :=
  ((Pi.monoidHom (fun n => (QuotientGroup.mk' (U O (n + 1)) : Oˣ →* _)))).codRestrict
    (projLimU O) (fun u n => by rw [Pi.monoidHom_apply, Pi.monoidHom_apply, lamU_mk])

/-- Each finite unit-quotient level `Oˣ ⧸ U O (n+1)` carries the discrete
topology (mirroring `instTopQuot` on the ring side), so the inverse limit
`projLimU` carries the product-of-discrete subspace topology. -/
local instance instTopQuotU (n : ℕ) : TopologicalSpace (Oˣ ⧸ U O (n + 1)) := ⊥

/-- Statement (ii): the canonical mapping `Oˣ ⟶ lim←ₙ Oˣ/U⁽ⁿ⁾` is an
isomorphism (of groups) AND a homeomorphism, mirroring the ring statement.  We
assert bijectivity (a group isomorphism) together with bicontinuity for the
unit-group topology on `Oˣ` (induced from `O`'s `𝔭`-adic topology, supplied via
`WithIdeal O` + `hWI`, which makes `O` an `IsTopologicalRing`) and the
inverse-limit topology on `lim←ₙ Oˣ/U⁽ⁿ⁾` (subspace of the product of discrete
levels).  This faithfully renders the book's "the same is true" carrying over
both "isomorphism" and "homeomorphism". -/
theorem statement_ii [WithIdeal O] (hWI : (WithIdeal.i : Ideal O) = pp O)
    [CompleteSpace O] :
    Function.Bijective (canonU O) ∧
      Continuous (canonU O) ∧ Continuous (Function.invFun (canonU O)) := by
  sorry

end II_4_5

end Neukirch_ANT_II_4_5
