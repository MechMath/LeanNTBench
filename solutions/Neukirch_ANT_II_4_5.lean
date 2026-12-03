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

local instance instDiscreteQuot (n : ℕ) : DiscreteTopology (O ⧸ (pp O) ^ (n+1)) := ⟨rfl⟩

private theorem adic [WithIdeal O] (hWI : (WithIdeal.i : Ideal O) = pp O) :
    IsAdic (pp O) := by
  change WithIdeal.i.adicTopology = (pp O).adicTopology
  rw [hWI]

private noncomputable def evaluation (n : ℕ) : projLim O →+* O ⧸ (pp O) ^ (n+1) :=
  (Pi.evalRingHom _ n).comp (projLim O).subtype

private theorem evaluation_compat (n : ℕ) :
    (Ideal.Quotient.factorPow (pp O) (Nat.le_succ (n+1))).comp (evaluation O (n+1)) =
      evaluation O n := by
  ext x
  exact x.property n

private noncomputable def fromLimit [IsAdicComplete (pp O) O] : projLim O →+* O :=
  IsAdicComplete.StrictMono.liftRingHom (pp O) (strictMono_nat_of_lt_succ (fun n => by omega))
    (evaluation O) (fun {n} => evaluation_compat O n)

private theorem fromLimit_spec [IsAdicComplete (pp O) O] (x : projLim O) (n : ℕ) :
    Ideal.Quotient.mk ((pp O)^(n+1)) (fromLimit O x) = x.val n := by
  exact IsAdicComplete.StrictMono.mk_liftRingHom (pp O)
    (strictMono_nat_of_lt_succ (fun n => by omega)) (evaluation O) (fun {n} => evaluation_compat O n) x

private theorem canon_injective : Function.Injective (canon O) := by
  intro a b hab
  apply IsHausdorff.eq_iff_smodEq (I := pp O) |>.mpr
  intro n
  have hn := congrArg (fun x : projLim O => x.val n) hab
  have hm : a - b ∈ (pp O)^(n+1) := Ideal.Quotient.eq.mp hn
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
    Ideal.pow_le_pow_right (Nat.le_succ n) hm

private theorem canon_surjective [IsAdicComplete (pp O) O] : Function.Surjective (canon O) := by
  intro x
  refine ⟨fromLimit O x, ?_⟩
  apply Subtype.ext
  funext n
  exact fromLimit_spec O x n

private theorem quotient_continuous [WithIdeal O]
    (hWI : (WithIdeal.i : Ideal O) = pp O) (n : ℕ) :
    Continuous (Ideal.Quotient.mk ((pp O)^(n+1))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, nhds_discrete (O ⧸ (pp O)^(n+1)), Filter.tendsto_pure]
  apply (adic O hWI).hasBasis_nhds x |>.mem_iff.mpr
  refine ⟨n+1, trivial, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact Ideal.Quotient.eq.mpr (by simpa using hz)

private theorem canon_continuous [WithIdeal O]
    (hWI : (WithIdeal.i : Ideal O) = pp O) : Continuous (canon O) :=
  (continuous_pi (fun n => quotient_continuous O hWI n)).subtype_mk _

private theorem continuous_of_quotients [WithIdeal O]
    (hWI : (WithIdeal.i : Ideal O) = pp O) {X : Type*} [TopologicalSpace X]
    (f : X → O) (hf : ∀ n, Continuous (fun x => Ideal.Quotient.mk ((pp O)^(n+1)) (f x))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((adic O hWI).hasBasis_nhds (f x)).tendsto_right_iff.mpr
  intro n _
  have h := (hf n).continuousAt (x := x)
  rw [ContinuousAt, nhds_discrete (O ⧸ (pp O)^(n+1)), Filter.tendsto_pure] at h
  filter_upwards [h] with y hy
  refine ⟨f y - f x, ?_, by simp⟩
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp hy)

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
  letI : T2Space O := (adic O hWI).isHausdorff_iff.mp inferInstance
  letI : IsAdicComplete (pp O) O := (adic O hWI).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  have hb := And.intro (canon_injective O) (canon_surjective O)
  refine ⟨hb, canon_continuous O hWI, ?_⟩
  apply continuous_of_quotients O hWI
  intro n
  have he : (fun x => Ideal.Quotient.mk ((pp O)^(n+1)) (Function.invFun (canon O) x)) =
      (fun x : projLim O => x.val n) := by
    funext x
    exact congrArg (fun y : projLim O => y.val n) (Function.rightInverse_invFun hb.2 x)
  rw [he]
  exact (continuous_apply n).comp continuous_subtype_val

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

local instance instDiscreteQuotU (n : ℕ) : DiscreteTopology (Oˣ ⧸ U O (n+1)) := ⟨rfl⟩

private def unitLevel (n : ℕ) : (Oˣ ⧸ U O (n+1)) →* O ⧸ (pp O)^(n+1) :=
  QuotientGroup.lift _ ((Ideal.Quotient.mk _).toMonoidHom.comp (Units.coeHom O)) (by
    intro u hu
    change Ideal.Quotient.mk _ (u : O) = 1
    rw [← map_one (Ideal.Quotient.mk ((pp O)^(n+1))), Ideal.Quotient.eq]
    exact hu)

private theorem unitLevel_injective (n : ℕ) : Function.Injective (unitLevel O n) := by
  intro a b h
  induction a using QuotientGroup.induction_on with | _ u =>
    induction b using QuotientGroup.induction_on with | _ v =>
      apply QuotientGroup.eq.mpr
      change ((↑(u⁻¹ * v) : O) - 1) ∈ (pp O)^(n+1)
      have he : (v : O) - u ∈ (pp O)^(n+1) := Ideal.Quotient.eq.mp h.symm
      have hf : (↑(u⁻¹ * v) : O) - 1 = (↑u⁻¹ : O) * ((v : O) - u) := by
        simp only [Units.val_mul, mul_sub, Units.inv_mul]
      rw [hf]
      exact Ideal.mul_mem_left _ _ he

private theorem unitLevel_compat (n : ℕ) (x : Oˣ ⧸ U O (n+1+1)) :
    lam O n (unitLevel O (n+1) x) = unitLevel O n (lamU O n x) := by
  induction x using QuotientGroup.induction_on
  rfl

private def toRingLimit : projLimU O →* projLim O where
  toFun x := ⟨fun n => unitLevel O n (x.val n), fun n => by
    rw [unitLevel_compat, x.property n]⟩
  map_one' := by
    apply Subtype.ext
    funext n
    exact map_one (unitLevel O n)
  map_mul' x y := by
    apply Subtype.ext
    funext n
    exact map_mul (unitLevel O n) _ _

private theorem toRingLimit_canon (u : Oˣ) :
    toRingLimit O (canonU O u) = canon O (u : O) := rfl

private theorem toRingLimit_injective : Function.Injective (toRingLimit O) := by
  intro a b h
  apply Subtype.ext
  funext n
  apply unitLevel_injective O n
  exact congrArg (fun x : projLim O => x.val n) h

private theorem canonU_bijective [IsAdicComplete (pp O) O] : Function.Bijective (canonU O) := by
  constructor
  · intro u v h
    apply Units.ext
    apply canon_injective O
    exact congrArg (toRingLimit O) h
  · intro x
    let a := fromLimit O (toRingLimit O x)
    let b := fromLimit O (toRingLimit O x⁻¹)
    have hab : a * b = 1 := by
      dsimp [a, b]
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    let u : Oˣ := ⟨a, b, hab, by rw [mul_comm]; exact hab⟩
    refine ⟨u, ?_⟩
    apply toRingLimit_injective O
    rw [toRingLimit_canon]
    apply Subtype.ext
    funext n
    exact fromLimit_spec O (toRingLimit O x) n

private theorem quotientU_continuous [WithIdeal O]
    (hWI : (WithIdeal.i : Ideal O) = pp O) (n : ℕ) :
    Continuous (QuotientGroup.mk' (U O (n+1))) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  rw [ContinuousAt, nhds_discrete (Oˣ ⧸ U O (n+1)), Filter.tendsto_pure]
  have h := ((quotient_continuous O hWI n).comp Units.continuous_val).continuousAt (x := u)
  rw [ContinuousAt, nhds_discrete (O ⧸ (pp O)^(n+1)), Filter.tendsto_pure] at h
  filter_upwards [h] with v hv
  exact unitLevel_injective O n hv

private theorem canonU_continuous [WithIdeal O]
    (hWI : (WithIdeal.i : Ideal O) = pp O) : Continuous (canonU O) :=
  (continuous_pi (fun n => quotientU_continuous O hWI n)).subtype_mk _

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
  letI : T2Space O := (adic O hWI).isHausdorff_iff.mp inferInstance
  letI : IsAdicComplete (pp O) O := (adic O hWI).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  have hb := canonU_bijective O
  refine ⟨hb, canonU_continuous O hWI, ?_⟩
  have hval : ∀ (f : projLimU O → Oˣ),
      (∀ n, Continuous (fun x => (canonU O (f x)).val n)) → Continuous (fun x => (f x : O)) := by
    intro f hf
    apply continuous_of_quotients O hWI
    intro n
    exact (continuous_of_discreteTopology (f := unitLevel O n)).comp (hf n)
  apply Units.continuous_iff.mpr
  constructor
  · apply hval
    intro n
    have he : (fun x => (canonU O (Function.invFun (canonU O) x)).val n) =
        (fun x : projLimU O => x.val n) := by
      funext x
      rw [Function.rightInverse_invFun hb.2 x]
    rw [he]
    exact (continuous_apply n).comp continuous_subtype_val
  · apply hval
    intro n
    have he : (fun x => (canonU O ((Function.invFun (canonU O) x)⁻¹)).val n) =
        (fun x : projLimU O => (x.val n)⁻¹) := by
      funext x
      rw [map_inv, Function.rightInverse_invFun hb.2 x]
      rfl
    rw [he]
    exact (continuous_of_discreteTopology (f := fun z : Oˣ ⧸ U O (n+1) => z⁻¹)).comp
      ((continuous_apply n).comp continuous_subtype_val)

end II_4_5

end Neukirch_ANT_II_4_5
