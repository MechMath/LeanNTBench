import Common.ClassField.InfiniteNormModule
import Common.LocalClassField.ConcreteLocalResidueDegree
import Common.LocalClassField.ConcreteLocalValuation

/-! # Concrete p-adic induced class field theory (statement support for NT-0306)

Constructions needed to STATE the repaired Neukirch IV.6 Ex4(b): for a genuine
p-adic base field `k` (finite over ℚ_p) the spectral norm induces its natural
complete locally compact topology (no topology parameter — the
indiscrete-topology counterexample to the pre-repair statement is thereby
excluded), the acting group is `Gal(SeparableClosure k / k)` with the Krull
topology, the coefficient group is `(SeparableClosure k)ˣ` with the canonical
action, and the degree/valuation are the concrete arithmetic-Frobenius degree
and normalized field valuation. `InducedTheory` packages the book's pinned
induced pair (both henselian conditions + the completed class-field axiom).

Concrete local-field constructions by Naganori Yamaguchi (assisted by OpenAI
Codex), Apache 2.0, imported from Common.LocalClassField; the topology bridge
is adapted from the private `valuativeTopology_of_valued` in
ConcreteLocalHenselianValuation.lean. Drafted as
`.workspace/tmp/NT0306BRepairedStatement.lean` (2026-10-22), coordinator-reviewed
and moved here unchanged in content.

Repair record: metadata/NT-0306-source-audit.md.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace LeanNTBench.ClassField.ConcretePadic

open LeanNTBench.ClassField.InfiniteNormModule
open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel NNReal Classical


/-- The finite reductions of the concrete local-class-formation model. -/
def reductionRingHom (n : ℕ) (hn : 0 < n) : ClassFormation.ZHat →+* ZMod n where
  toFun := ClassFormation.zHatReduction n hn
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The canonical p-adic coordinate, specified by all p-power reductions. -/
def primeCoordinate (q : Nat.Primes) : ClassFormation.ZHat →+* ℤ_[(q : ℕ)] :=
  PadicInt.lift (f := fun n => reductionRingHom ((q : ℕ) ^ n)
      (pow_pos q.property.pos n)) (by
    intro m n hmn
    ext z
    exact ClassFormation.zHatReduction_transition
      (pow_pos q.property.pos m) (pow_pos q.property.pos n)
      (pow_dvd_pow (q : ℕ) hmn) z)

/-- The canonical change of model for profinite integers. No map is supplied
as a theorem parameter; its coordinates are the actual compatible reductions. -/
def toZHatModel : ClassFormation.ZHat →+* ZHatModel where
  toFun z q := primeCoordinate q z
  map_zero' := by funext q; exact map_zero (primeCoordinate q)
  map_one' := by funext q; exact map_one (primeCoordinate q)
  map_add' z w := by funext q; exact map_add (primeCoordinate q) z w
  map_mul' z w := by funext q; exact map_mul (primeCoordinate q) z w

@[simp] theorem primeCoordinate_reduction (q : Nat.Primes) (n : ℕ)
    (z : ClassFormation.ZHat) :
    PadicInt.toZModPow n (toZHatModel z q) =
      ClassFormation.zHatReduction ((q : ℕ) ^ n) (pow_pos q.property.pos n) z := by
  change PadicInt.toZModPow n (primeCoordinate q z) = _
  unfold primeCoordinate
  exact DFunLike.congr_fun (PadicInt.lift_spec (by
    intro m n hmn
    ext w
    exact ClassFormation.zHatReduction_transition
      (pow_pos q.property.pos m) (pow_pos q.property.pos n)
      (pow_dvd_pow (q : ℕ) hmn) w) n) z

/- The next bridge uses the given valued-field topology, not a new topology.
Its proof is copied/adapted from ConcreteLocalHenselianValuation. -/
theorem valuativeTopology_of_valued
    (F : Type) (Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued F Γ]
    [Valuation.IsNontrivial (Valued.v : Valuation F Γ)] :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation F Γ)
    IsValuativeTopology F := by
  let v : Valuation F Γ := Valued.v
  let : ValuativeRel F := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).2 inferInstance
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ.mapEquiv (ValuativeRel.ValueGroupWithZero.orderMonoidIso v).symm, ?_⟩
    intro z hz
    apply hδ
    exact (ValuativeRel.valuation_lt_symm_orderMonoidIso v δ.1 z).1
      (by simpa using hz)
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.mapEquiv (ValuativeRel.ValueGroupWithZero.orderMonoidIso v), ?_⟩
    intro z hz
    apply hγ
    have hz' : v.restrict z <
        (ValuativeRel.ValueGroupWithZero.orderMonoidIso v) γ.1 := hz
    exact (ValuativeRel.restrict_lt_orderMonoidIso v γ.1 z).1 hz'

/-- The spectral norm on a finite p-adic extension is ultrametric. -/
theorem spectral_ultrametric (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] :
    letI := spectralNorm.nontriviallyNormedField ℚ_[p] k
    IsUltrametricDist k := by
  letI := spectralNorm.nontriviallyNormedField ℚ_[p] k
  refine ⟨fun x y z => ?_⟩
  change spectralNorm ℚ_[p] k (x - z) ≤
    max (spectralNorm ℚ_[p] k (x - y)) (spectralNorm ℚ_[p] k (y - z))
  rw [← sub_add_sub_cancel x y z]
  exact isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := k) (x - y) (y - z)

/-- A locally compact ultrametric field has the local-field structure for
its actual norm topology and its norm valuation. -/
@[implicit_reducible]
def normLocalField (k : Type) [NontriviallyNormedField k]
    [LocallyCompactSpace k] [IsUltrametricDist k] :
    letI : Valued k ℝ≥0 := NormedField.toValued
    letI : ValuativeRel k := ValuativeRel.ofValuation (NormedField.valuation (K := k))
    IsNonarchimedeanLocalField k := by
  letI : Valued k ℝ≥0 := NormedField.toValued
  let v : Valuation k ℝ≥0 := NormedField.valuation
  letI : ValuativeRel k := ValuativeRel.ofValuation v
  letI : v.Compatible := Valuation.Compatible.ofValuation v
  letI : v.IsNontrivial := inferInstance
  exact
    { toIsValuativeTopology := valuativeTopology_of_valued k ℝ≥0
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := (ValuativeRel.isNontrivial_iff_isNontrivial v).2 inferInstance }

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The actual absolute Galois group, with its canonical Krull topology. -/
abbrev G := Gal(SeparableClosure k / k)

/-- The actual multiplicative coefficient module. Its action is Mathlib's
canonical action of field automorphisms on units. -/
abbrev A := (SeparableClosure k)ˣ

/-- Arithmetic-Frobenius degree from the actual residue algebraic closure. -/
def degree (σ : G k) : ZHatModel :=
  toZHatModel (Multiplicative.toAdd (localResidueDegree k σ))

/-- The actual base valuation on invariant units, with a positive value on
an ordinary uniformizer. The concrete stack's order-preserving value-group
identification has value -1 on a uniformizer, hence the minus sign. -/
def baseValuation (a : fixedSub (G k) (A k) ⊤) : ZHatModel :=
  toZHatModel (-concreteBaseValuation k
    ⟨Additive.ofMul a.1, by
      intro σ
      exact a.2 σ.1 (Subgroup.mem_top _)⟩)

/-- The natural topology on the separable closure induced by the extension
of the base valuation. No independent coefficient topology is quantified. -/
@[implicit_reducible]
def separableTopology : TopologicalSpace (SeparableClosure k) :=
  (Valued.mk' (LocalFieldTheory.localSeparableValuationSubring k).valuation).toUniformSpace.toTopologicalSpace

/-- The base component of a norm-compatible family, retaining its fixedness. -/
def baseComponent (H : Subgroup (G k)) (s : AHatSub (G k) (A k) H) :
    fixedSub (G k) (A k) ⊤ :=
  ⟨s.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩,
    s.2.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩⟩

/-- Full induced theory, including both henselian conditions and both
cyclic class-field axioms. All norms are the actual completed-family norms.
The topology used for continuity is induced by the natural valuation on the
separable closure and then by the product/subspace topology on AHatSub. -/
def InducedTheory (HK : Subgroup (G k)) : Prop :=
  letI : TopologicalSpace (SeparableClosure k) := separableTopology k
  ∃ (dK : HK → ZHatModel) (vK : AHatSub (G k) (A k) HK → ZHatModel),
    -- f_K d_K = d restricted to G_K.
    (∀ σ : HK, dIndex (G k) (degree k) HK • dK σ = degree k (σ : G k)) ∧
    (∀ σ τ : HK, dK (σ * τ) = dK σ + dK τ) ∧
    Continuous dK ∧ Function.Surjective dK ∧
    -- f_K v_K = v composed with the base-level norm projection.
    (∀ s : AHatSub (G k) (A k) HK,
      dIndex (G k) (degree k) HK • vK s = baseValuation k (baseComponent k HK s)) ∧
    (∀ s t : AHatSub (G k) (A k) HK, vK (s * t) = vK s + vK t) ∧
    Continuous vK ∧
    -- Henselian (i): the image contains Z and has quotient Z/nZ modulo n.
    (∀ m : ℤ, ∃ s : AHatSub (G k) (A k) HK, vK s = (m : ZHatModel)) ∧
    (∀ n : ℕ, 0 < n →
      (∀ s : AHatSub (G k) (A k) HK,
        ∃ (m : ℤ) (t : AHatSub (G k) (A k) HK),
          vK s = (m : ZHatModel) + n • vK t) ∧
      (∀ (m : ℤ) (t : AHatSub (G k) (A k) HK),
        (m : ZHatModel) = n • vK t → (n : ℤ) ∣ m)) ∧
    -- Henselian (ii): image of the norm has the correct relative inertia factor.
    (∀ HL : Subgroup (G k), IsClosed (HL : Set (G k)) → ∀ h : HL ≤ HK,
      (HL.subgroupOf HK).index ≠ 0 →
      (Set.range fun s : AHatSub (G k) (A k) HL =>
        vK (hatNorm (G k) (A k) HL HK h s)) =
        (fun z : ZHatModel =>
          (AddSubgroup.closure (dK '' {σ : HK | (σ : G k) ∈ HL})).index • z) ''
          Set.range vK) ∧
    -- Norm index and norm kernel = actual augmentation, at every finite cyclic
    -- extension over every finite intermediate extension of the new base.
    CompletedClassFieldAxiom (G k) (A k) HK



/-- The concrete `d` and `v` for the completed reciprocity square:
`d := ConcretePadic.degree k` (the actual arithmetic-Frobenius degree) and
`v := topValuation k`, the extension of the concrete base valuation
(`ConcretePadic.baseValuation`, the normalized field valuation on base-fixed
units) to all of the coefficient module, evaluating to `0` off the base-fixed
part.  The choice off the base-fixed part is mathematically INERT for the
statement: `IsCompletedReciprocity` evaluates `v` only at the `⊤`-level
component of a family (base-fixed), where `topValuation` agrees with
`baseValuation` by construction.  (Statement support for the repaired
NT-0306 statement_c, 2026-10-22; drafted in
`.workspace/tmp/NT0306CLRepairedStatementC.lean`.) -/
noncomputable def topValuation (a : ConcretePadic.A k) : ZHatModel :=
  if h : a ∈ fixedSub (ConcretePadic.G k) (ConcretePadic.A k) ⊤ then
    ConcretePadic.baseValuation k ⟨a, h⟩
  else 0

/-- `topValuation` agrees with the concrete base valuation on base-fixed
elements. -/
theorem topValuation_eq_baseValuation (a : ConcretePadic.A k)
    (h : a ∈ fixedSub (ConcretePadic.G k) (ConcretePadic.A k) ⊤) :
    topValuation k a = ConcretePadic.baseValuation k ⟨a, h⟩ := by
  rw [topValuation, dif_pos h]

end LeanNTBench.ClassField.ConcretePadic

end
