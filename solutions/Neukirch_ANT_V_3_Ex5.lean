/- @problem
id:          NT-0349
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_3_Ex5.lean
status:      in-review
targets:     exercise_3_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/358
upstream:
reviewed_by:
defects:
-/
/-
NT-0349 standalone verified solution (2026-10-22).

Target: `Bench/hard_unproved/Neukirch_ANT_V_3_Ex5.lean` — Neukirch, Algebraic
Number Theory, Ch. V, §3 Exercise 5: the six properties of the Witt
norm-residue symbol `[x, a]` for equal-characteristic-p nonarchimedean local
fields.

Assembled and inlined from the verified NT0349 scratch chain under
`.workspace/tmp/` (modules `nt0349_partial`, `NT0349ArtinTowerRestrict`,
`NT0349PropertyTwo`, `NT0349ActualCharacterRealization`,
`NT0349ActualASWNormIntersection`, `NT0349PropertySixForward`,
`NT0349ExistenceFactors`, `NT0349UnramifiedNormContainment`,
`NT0349UnramifiedFactor`, `NT0349Assembly`, `NT0349Teichmuller`,
`NT0349CohenIso`, `NT0349CohenField`, `NT0349CompletedThetaPrimitive`,
`NT0349Transport`, `NT0349RamifiedFactor`, `NT0349Capstone`), so that the only
imports are Mathlib and `Common.LocalField.WittNormResidueSymbol` — the sole
Common import of the statement authority file.

Every Common module used by the scratch chain is reachable transitively from
that import, except for the two Kummer-character abbreviations of
`Common/LocalField/KummerCharacters.lean` and the cyclic-character
finite-field construction of `Common/LocalField/AbsoluteLocalTatePairing.lean`
(plus its `IsSepClosure` instance for intermediate fields), which are inlined
verbatim below (the Tate-pairing definitions of that file are not used by the
chain and are omitted).

The final `RamifiedFactorInput` hypothesis (the sharp Lubin–Tate norm
containment `N(T/K) ⊆ ⟨ϖ⟩ × U^(m)`) is DISCHARGED in
`NT0349RamifiedFactor.ramifiedFactorInput` via the Cohen/Teichmüller
transport `𝓀[K]⸨X⸩ ≃+* K` of the completed-theta model computation
(`NT0349CompletedThetaPrimitive`), the principal-unit quotient cardinality
tower, and the class-formation index theorem.

Final target:
  `Neukirch_ANT_V_3_Ex5.Neukirch.Chapter5.Exercises.exercise_3_5`
depending only on [propext, Classical.choice, Quot.sound] (see the
`#print axioms` line at the end of this file).
-/
import Mathlib
import Common.LocalField.WittNormResidueSymbol

/-! ===== inlined from `Common/LocalField/KummerCharacters.lean` (fragment) =====

The two character-group abbreviations used by the scratch chain. -/

section NT0349Inline_KummerCharacters

namespace LeanNTBench.LocalField

open scoped Classical

/-- Continuous characters on the actual Galois group over a chosen common
algebraic closure, representing `H¹(K, ℤ/nℤ)` for the trivial action. -/
abbrev H1CyclicCharactersOver (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] (n : ℕ) :=
  (Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod n)

/-- The same character group with Mathlib's chosen separable closure. -/
abbrev H1CyclicCharacters (K : Type*) [Field K] (n : ℕ) :=
  H1CyclicCharactersOver K (SeparableClosure K) n

end LeanNTBench.LocalField

end NT0349Inline_KummerCharacters

/-! ===== inlined from `Common/LocalField/AbsoluteLocalTatePairing.lean` (fragment) =====

The field cut out by a continuous cyclic character, its finiteness and
Galois/abelian properties, and the induced finite character; the
Tate-pairing definitions of the source file are unused by the chain and are
omitted. -/

noncomputable section NT0349Inline_AbsoluteLocalTatePairing

namespace LeanNTBench.LocalField

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (n : ℕ)

private abbrev G34 := Ω ≃ₐ[K] Ω

private def cyclicCharacterKernelOver (χ : H1CyclicCharactersOver K Ω n) :
    ClosedSubgroup (G34 K Ω) :=
  ⟨χ.toMonoidHom.ker, by
    change IsClosed (χ ⁻¹' {1})
    exact IsClosed.preimage χ.continuous isClosed_singleton⟩

/-- The field cut out by an actual continuous cyclic Galois character. -/
def cyclicCharacterFieldOver (χ : H1CyclicCharactersOver K Ω n) :
    IntermediateField K (Ω) :=
  IntermediateField.fixedField χ.toMonoidHom.ker

theorem cyclicCharacterFieldOver_finite (χ : H1CyclicCharactersOver K Ω n) :
    FiniteDimensional K (cyclicCharacterFieldOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  have hopen : IsOpen (H : Set (G34 K Ω)) := by
    change IsOpen (χ ⁻¹' {1})
    exact χ.continuous.isOpen_preimage _ (isOpen_discrete _)
  have hfix : (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup = H.1 := by
    exact InfiniteGalois.fixingSubgroup_fixedField H
  apply (InfiniteGalois.isOpen_iff_finite
    (cyclicCharacterFieldOver K Ω n χ)).mp
  rw [hfix]
  exact hopen

theorem cyclicCharacterFieldOver_isGalois (χ : H1CyclicCharactersOver K Ω n) :
    IsGalois K (cyclicCharacterFieldOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  have hfix : (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup = H.1 :=
    InfiniteGalois.fixingSubgroup_fixedField H
  apply (InfiniteGalois.normal_iff_isGalois
    (cyclicCharacterFieldOver K Ω n χ)).mp
  rw [hfix]
  exact χ.toMonoidHom.normal_ker

/-- The finite Galois character induced by a continuous absolute character. -/
def cyclicCharacterFiniteOver (χ : H1CyclicCharactersOver K Ω n) :
    (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K] cyclicCharacterFieldOver K Ω n χ) →*
      Multiplicative (ZMod n) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  letI : H.Normal := χ.toMonoidHom.normal_ker
  let e := InfiniteGalois.normalAutEquivQuotient H
  let q := QuotientGroup.quotientKerEquivRange χ.toMonoidHom
  exact χ.toMonoidHom.range.subtype.comp (q.toMonoidHom.comp e.symm.toMonoidHom)

theorem cyclicCharacterFiniteOver_injective (χ : H1CyclicCharactersOver K Ω n) :
    Function.Injective (cyclicCharacterFiniteOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  letI : H.Normal := χ.toMonoidHom.normal_ker
  let e := InfiniteGalois.normalAutEquivQuotient H
  let q := QuotientGroup.quotientKerEquivRange χ.toMonoidHom
  exact Subtype.val_injective.comp (q.injective.comp e.symm.injective)

/-- The chosen absolute separable closure of `K` is also a separable closure
of every intermediate finite extension `L`. -/
instance finiteIntermediate_isSepClosure
    (L : IntermediateField K (SeparableClosure K)) :
    IsSepClosure L (SeparableClosure K) := by
  letI : Algebra.IsSeparable L (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K L (SeparableClosure K)
  exact ⟨IsSepClosure.sep_closed K, inferInstance⟩

end LeanNTBench.LocalField

end NT0349Inline_AbsoluteLocalTatePairing




/-! ===== inlined from `nt0349_partial.lean` ===== -/

section NT0349Inline_nt0349_partial

namespace NT0349Partial
open LeanNTBench.LocalField
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : ℕ)

theorem property_one (x : TruncatedWittVector p n K) (a : Kˣ) :
    primeFieldTruncatedWittMap p n (artinSchreierWittRootField p K n x)
      (wittNormResidueSymbol p K n x a) =
      artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a) := by
  exact artinSchreierWittCharacter_spec p K n x _

theorem property_three (x : TruncatedWittVector p n K) (a b : Kˣ) :
    wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b := by
  change artinSchreierWittCharacter p K n x
      (wittLocalArtinHom p K n x (a * b)) = _
  rw [map_mul]
  exact artinSchreierWittCharacter_mul p K n x _ _

theorem property_four (x : TruncatedWittVector p n K) (a : Kˣ) :
    wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a := by
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hk := ClassFormation.concreteAbelianArtinHom_ker K
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootEmbedding p K n x)
    (LocalClassFieldTheory.localResidueDatum K)
    (LocalClassFieldTheory.concreteLocalHenselianValuation K)
    (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 := by
    have h := (artinSchreierWittCharacterHom p K n x).map_one
    exact congrArg Multiplicative.toAdd h
  constructor
  · intro h
    have hchar : artinSchreierWittCharacter p K n x
        (wittLocalArtinHom p K n x a) =
        artinSchreierWittCharacter p K n x 1 := by
      simpa [wittNormResidueSymbol, hzero] using h
    have hartin : wittLocalArtinHom p K n x a = 1 :=
      (artinSchreierWittCharacter_injective p K n x) hchar
    change a ∈ (artinSchreierWittRootNorm p K n x).range
    change a ∈ ClassFieldTheory.fieldNormSubgroup K
      (artinSchreierWittRootField p K n x)
    rw [← hk]
    exact hartin
  · intro h
    have hartin : wittLocalArtinHom p K n x a = 1 := by
      have hn : a ∈ ClassFieldTheory.fieldNormSubgroup K
          (artinSchreierWittRootField p K n x) := h
      rw [← hk] at hn
      exact hn
    simp [wittNormResidueSymbol, hartin, hzero]

theorem property_five_forward (x : TruncatedWittVector p n K)
    (h : ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0) :
    x ∈ artinSchreierWittRange p n K := by
  let L := artinSchreierWittRootField p K n x
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 := by
    exact congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n x).map_one)
  have hfix (σ : L ≃ₐ[K] L) : σ = 1 := by
    obtain ⟨a, ha⟩ := ClassFormation.concreteAbelianArtinHom_surjective K L
      (artinSchreierWittRootEmbedding p K n x)
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K) σ
    apply artinSchreierWittCharacter_injective p K n x
    rw [← ha]
    exact (h a).trans hzero.symm
  have hcoord (i : Fin n) :
      (artinSchreierWittRootInField p K n x).coeff i ∈
        Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := L) _).2
    intro σ
    rw [hfix σ]
    rfl
  let y : TruncatedWittVector p n K :=
    TruncatedWittVector.mk p fun i => Classical.choose (hcoord i)
  have hy : truncatedWittMap (algebraMap K L) y =
      artinSchreierWittRootInField p K n x := by
    apply TruncatedWittVector.ext
    intro i
    simpa [y, truncatedWittMap_coeff] using Classical.choose_spec (hcoord i)
  change ∃ y, truncatedArtinSchreierWitt p n K y = x
  refine ⟨y, ?_⟩
  apply truncatedWittMap_injective (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
  rw [truncatedWittMap_artinSchreierWitt, hy]
  exact artinSchreierWittRootInField_eq p K n x

theorem property_five_reverse (x : TruncatedWittVector p n K)
    (hx : x ∈ artinSchreierWittRange p n K) :
    ∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0 := by
  obtain ⟨b, rfl⟩ := hx
  let L := artinSchreierWittRootField p K n (truncatedArtinSchreierWitt p n K b)
  let ξ := artinSchreierWittRootInField p K n (truncatedArtinSchreierWitt p n K b)
  let β := truncatedWittMap (algebraMap K L) b
  have hker : truncatedArtinSchreierWitt p n L (ξ - β) = 0 := by
    rw [map_sub, artinSchreierWittRootInField_eq,
      ← truncatedWittMap_artinSchreierWitt]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n L)) (ξ - β)).mpr hker
  have hfix (σ : L ≃ₐ[K] L) :
      truncatedWittMap σ.toRingEquiv.toRingHom ξ = ξ := by
    have hconst : truncatedWittMap σ.toRingEquiv.toRingHom
        (primeFieldTruncatedWittMap p n L c) =
        primeFieldTruncatedWittMap p n L c := by
      apply TruncatedWittVector.ext
      intro i
      simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
      exact RingHom.congr_fun (Subsingleton.elim
        (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) L))
        (ZMod.castHom (dvd_refl p) L)) (c.coeff i)
    have hβ : truncatedWittMap σ.toRingEquiv.toRingHom β = β := by
      apply TruncatedWittVector.ext
      intro i
      simp [β, truncatedWittMap_coeff, σ.commutes]
    have hξ : ξ = primeFieldTruncatedWittMap p n L c + β := by
      calc
        ξ = (ξ - β) + β := (sub_add_cancel _ _).symm
        _ = primeFieldTruncatedWittMap p n L c + β := by rw [hc]
    rw [hξ, map_add, hconst, hβ]
  intro a
  have hzero : artinSchreierWittCharacter p K n
      (truncatedArtinSchreierWitt p n K b) 1 = 0 :=
    congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n
        (truncatedArtinSchreierWitt p n K b)).map_one)
  have hchar (σ : L ≃ₐ[K] L) :
      artinSchreierWittCharacter p K n
        (truncatedArtinSchreierWitt p n K b) σ = 0 := by
    apply primeFieldTruncatedWittMap_injective p n L
    rw [artinSchreierWittCharacter_spec, map_zero]
    change truncatedWittMap σ.toRingEquiv.toRingHom ξ - ξ = 0
    rw [hfix σ]
    exact sub_self _
  exact hchar _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem coboundary_root_field_eq_bot (b : TruncatedWittVector p n K) :
    artinSchreierWittRootField p K n
      (truncatedArtinSchreierWitt p n K b) = ⊥ := by
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n
    (truncatedArtinSchreierWitt p n K b)
  let β := truncatedWittMap (algebraMap K (AlgebraicClosure K)) b
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K) (ξ - β) = 0 := by
    rw [map_sub, artinSchreierWittRootInAlgebraicClosure_eq,
      ← truncatedWittMap_artinSchreierWitt]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (AlgebraicClosure K)))
      (ξ - β)).mpr hker
  have hfac : (algebraMap K (AlgebraicClosure K)).comp
      (ZMod.castHom (dvd_refl p) K) =
      ZMod.castHom (dvd_refl p) (AlgebraicClosure K) :=
    RingHom.ext_zmod _ _
  have hconst : truncatedWittMap (algebraMap K (AlgebraicClosure K))
      (primeFieldTruncatedWittMap p n K c) =
        primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun hfac (c.coeff i)
  have hξ : ξ = truncatedWittMap (algebraMap K (AlgebraicClosure K))
      (b + primeFieldTruncatedWittMap p n K c) := by
    rw [map_add, hconst]
    change ξ = β + primeFieldTruncatedWittMap p n (AlgebraicClosure K) c
    rw [hc]
    abel
  apply le_antisymm ?_ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨i, rfl⟩
  have hi := congrArg (TruncatedWittVector.coeff i) hξ
  rw [truncatedWittMap_coeff] at hi
  change ξ.coeff i ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
  rw [hi, IntermediateField.mem_bot]
  exact ⟨(b + primeFieldTruncatedWittMap p n K c).coeff i, rfl⟩

theorem property_five (x : TruncatedWittVector p n K) :
    (∀ a : Kˣ, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K := by
  constructor
  · exact property_five_forward n x
  · exact property_five_reverse n x

theorem property_six_reverse (a : Kˣ)
    (ha : IsPpowUnit K p n a) :
    ∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0 := by
  obtain ⟨b, rfl⟩ := ha
  intro x
  have hcard : Fintype.card (primeFieldTruncatedWitt p n) = p ^ n := by
    rw [TruncatedWittVector.card, ZMod.card]
  have hz : (p ^ n) • wittNormResidueSymbol p K n x b = 0 := by
    rw [← hcard]
    exact card_nsmul_eq_zero
  change artinSchreierWittCharacter p K n x
    (wittLocalArtinHom p K n x (b ^ p ^ n)) = 0
  rw [map_pow]
  have hm : ∀ m : ℕ, artinSchreierWittCharacter p K n x
      ((wittLocalArtinHom p K n x b) ^ m) =
        m • artinSchreierWittCharacter p K n x
          (wittLocalArtinHom p K n x b) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, zero_nsmul]
              exact congrArg Multiplicative.toAdd
                ((artinSchreierWittCharacterHom p K n x).map_one)
    | succ m ih =>
      rw [pow_succ, artinSchreierWittCharacter_mul, ih, succ_nsmul]
  exact (hm _).trans hz

/-- Clause (vi) reduces exactly to identifying the intersection of the
concrete Witt-root norm groups with the group of `p ^ n`-th powers. -/
theorem property_six_norm_reduction (a : Kˣ) :
    (∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0) ↔
    (∀ x : TruncatedWittVector p n K,
      IsArtinSchreierWittRootNorm p K n x a) := by
  exact forall_congr' fun x => property_four n x a

theorem property_six_of_norm_intersection
    (h : ∀ a : Kˣ,
      (∀ x : TruncatedWittVector p n K,
        IsArtinSchreierWittRootNorm p K n x a) →
        IsPpowUnit K p n a)
    (a : Kˣ) :
    (∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0) ↔
        IsPpowUnit K p n a := by
  constructor
  · exact h a ∘ (property_six_norm_reduction n a).mp
  · exact property_six_reverse n a

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_root_comparison (x y : TruncatedWittVector p n K) :
    ∃ c : primeFieldTruncatedWitt p n,
      artinSchreierWittRootInAlgebraicClosure p K n (x + y) =
        artinSchreierWittRootInAlgebraicClosure p K n x +
          artinSchreierWittRootInAlgebraicClosure p K n y +
            primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
  let ξ := artinSchreierWittRootInAlgebraicClosure p K n (x + y)
  let η := artinSchreierWittRootInAlgebraicClosure p K n x +
    artinSchreierWittRootInAlgebraicClosure p K n y
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure K)
      (ξ - η) = 0 := by
    rw [map_sub, show ξ = artinSchreierWittRootInAlgebraicClosure p K n (x + y) from rfl]
    rw [artinSchreierWittRootInAlgebraicClosure_eq, map_add]
    dsimp only [η]
    rw [map_add, artinSchreierWittRootInAlgebraicClosure_eq,
      artinSchreierWittRootInAlgebraicClosure_eq]
    exact sub_self _
  obtain ⟨c, hc⟩ := ((Set.ext_iff.mp
    (primeFieldTruncatedWittMap_range_eq_ker p n (AlgebraicClosure K)))
      (ξ - η)).mpr hker
  refine ⟨c, ?_⟩
  change ξ = η + primeFieldTruncatedWittMap p n (AlgebraicClosure K) c
  rw [hc]
  abel

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_root_field_le (x y : TruncatedWittVector p n K) :
    artinSchreierWittRootField p K n (x + y) ≤
      artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y := by
  let M := artinSchreierWittRootField p K n x ⊔
    artinSchreierWittRootField p K n y
  obtain ⟨c, hc⟩ := additive_root_comparison n x y
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨i, rfl⟩
  let X : TruncatedWittVector p n M := TruncatedWittVector.mk p
    (fun j => ⟨(artinSchreierWittRootInAlgebraicClosure p K n x).coeff j,
      (le_sup_left : artinSchreierWittRootField p K n x ≤ M)
        (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩)
  let Y : TruncatedWittVector p n M := TruncatedWittVector.mk p
    (fun j => ⟨(artinSchreierWittRootInAlgebraicClosure p K n y).coeff j,
      (le_sup_right : artinSchreierWittRootField p K n y ≤ M)
        (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩)
  have hX : truncatedWittMap M.subtype X =
      artinSchreierWittRootInAlgebraicClosure p K n x := by
    ext j
    rw [truncatedWittMap_coeff]
    rfl
  have hY : truncatedWittMap M.subtype Y =
      artinSchreierWittRootInAlgebraicClosure p K n y := by
    ext j
    rw [truncatedWittMap_coeff]
    rfl
  have hC : truncatedWittMap M.subtype
      (primeFieldTruncatedWittMap p n M c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext j
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (M.subtype.comp (ZMod.castHom (dvd_refl p) M))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff j)
  have hroot : artinSchreierWittRootInAlgebraicClosure p K n (x + y) =
      truncatedWittMap M.subtype (X + Y + primeFieldTruncatedWittMap p n M c) := by
    rw [map_add, map_add, hX, hY, hC]
    exact hc
  have hi := congrArg (TruncatedWittVector.coeff i) hroot
  rw [truncatedWittMap_coeff] at hi
  change (artinSchreierWittRootInAlgebraicClosure p K n (x + y)).coeff i ∈ M
  rw [hi]
  exact Subtype.property _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Additivity of the displacement of arbitrary chosen Witt roots under one
ambient Galois automorphism. This is the algebraic part of clause (ii). -/
theorem ambient_displacement_add (x y : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (truncatedWittMap σ.toRingEquiv.toRingHom
        (artinSchreierWittRootInAlgebraicClosure p K n (x + y)) -
      artinSchreierWittRootInAlgebraicClosure p K n (x + y)) =
      (truncatedWittMap σ.toRingEquiv.toRingHom
          (artinSchreierWittRootInAlgebraicClosure p K n x) -
        artinSchreierWittRootInAlgebraicClosure p K n x) +
      (truncatedWittMap σ.toRingEquiv.toRingHom
          (artinSchreierWittRootInAlgebraicClosure p K n y) -
        artinSchreierWittRootInAlgebraicClosure p K n y) := by
  obtain ⟨c, hc⟩ := additive_root_comparison n x y
  have hconst : truncatedWittMap σ.toRingEquiv.toRingHom
      (primeFieldTruncatedWittMap p n (AlgebraicClosure K) c) =
      primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (σ.toRingEquiv.toRingHom.comp
          (ZMod.castHom (dvd_refl p) (AlgebraicClosure K)))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff i)
  rw [hc, map_add, map_add, hconst]
  abel

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A compositum of two abelian Galois intermediate fields is abelian Galois. -/
theorem abelianGalois_sup
    (E F : IntermediateField K (AlgebraicClosure K))
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    IsAbelianGalois K ↑(E ⊔ F : IntermediateField K (AlgebraicClosure K)) := by
  let M : IntermediateField K (AlgebraicClosure K) := E ⊔ F
  haveI : IsGalois K M := inferInstance
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  obtain ⟨σ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (K₁ := M) (E := AlgebraicClosure K) σ
  obtain ⟨τ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (K₁ := M) (E := AlgebraicClosure K) τ
  let δ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    (σ' * τ') / (τ' * σ')
  have hE : δ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom E) σ')
        ((AlgEquiv.restrictNormalHom E) τ')]
    exact div_self' _
  have hF : δ ∈ F.fixingSubgroup := by
    rw [← F.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom F) σ')
        ((AlgEquiv.restrictNormalHom F) τ')]
    exact div_self' _
  have hM : δ ∈ M.fixingSubgroup := by
    rw [show M.fixingSubgroup = E.fixingSubgroup ⊓ F.fixingSubgroup from
      IntermediateField.fixingSubgroup_sup]
    exact ⟨hE, hF⟩
  have hδ : (AlgEquiv.restrictNormalHom M) δ = 1 := by
    rw [← M.restrictNormalHom_ker] at hM
    exact MonoidHom.mem_ker.mp hM
  dsimp [δ] at hδ
  rw [map_div, map_mul, map_mul, div_eq_one] at hδ
  exact hδ

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem separable_image_le
    (E F : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsSeparable K E] [Algebra.IsSeparable K F]
    (hEF : E ≤ F) :
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) E)).fieldRange ≤
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) F)).fieldRange := by
  intro z hz
  obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  apply AlgHom.mem_fieldRange.mpr
  refine ⟨IntermediateField.inclusion hEF w, ?_⟩
  apply Subtype.ext
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem additive_common_root_field_isAbelianGalois
    (x y : TruncatedWittVector p n K) :
    IsAbelianGalois K
      ↑((artinSchreierWittRootField p K n x) ⊔
        (artinSchreierWittRootField p K n y) :
          IntermediateField K (AlgebraicClosure K)) := by
  letI : IsAbelianGalois K (artinSchreierWittRootField p K n x) :=
    { is_comm := inferInstance }
  letI : IsAbelianGalois K (artinSchreierWittRootField p K n y) :=
    { is_comm := inferInstance }
  exact abelianGalois_sup
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootField p K n y)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem separable_image_isAbelianGalois
    (E : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsSeparable K E] [IsAbelianGalois K E] :
    IsAbelianGalois K
      ↑(IntermediateField.inclusion
        (le_separableClosure K (AlgebraicClosure K) E)).fieldRange := by
  let e := ClassFormation.concreteFiniteFieldRangeEquiv K E
    (IntermediateField.inclusion
      (le_separableClosure K (AlgebraicClosure K) E))
  letI : IsGalois K
      (IntermediateField.inclusion
        (le_separableClosure K (AlgebraicClosure K) E)).fieldRange :=
    IsGalois.of_algEquiv e
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  let q := AlgEquiv.autCongr e
  obtain ⟨σ', rfl⟩ := q.surjective σ
  obtain ⟨τ', rfl⟩ := q.surjective τ
  change (AlgEquiv.autCongr e) σ' * (AlgEquiv.autCongr e) τ' =
    (AlgEquiv.autCongr e) τ' * (AlgEquiv.autCongr e) σ'
  rw [← map_mul, ← map_mul, mul_comm]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Evaluating the chosen Witt character on an ambient automorphism agrees
with displacement of its root in the ambient algebraic closure. -/
theorem ambient_character_spec
    (x : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    primeFieldTruncatedWittMap p n (AlgebraicClosure K)
      (artinSchreierWittCharacter p K n x
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n x)) σ)) =
      truncatedWittMap σ.toRingEquiv.toRingHom
        (artinSchreierWittRootInAlgebraicClosure p K n x) -
        artinSchreierWittRootInAlgebraicClosure p K n x := by
  let E := artinSchreierWittRootField p K n x
  let τ := (AlgEquiv.restrictNormalHom E) σ
  have hroot : truncatedWittMap E.subtype
      (artinSchreierWittRootInField p K n x) =
        artinSchreierWittRootInAlgebraicClosure p K n x := by
    ext i
    rw [truncatedWittMap_coeff]
    rfl
  have hconst (c : primeFieldTruncatedWitt p n) :
      truncatedWittMap E.subtype
        (primeFieldTruncatedWittMap p n E c) =
          primeFieldTruncatedWittMap p n (AlgebraicClosure K) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap] using
      RingHom.congr_fun (RingHom.ext_zmod
        (E.subtype.comp (ZMod.castHom (dvd_refl p) E))
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure K))) (c.coeff i)
  rw [← hconst, artinSchreierWittCharacter_spec]
  change truncatedWittMap E.subtype
      (truncatedWittMap
        ((AlgEquiv.restrictNormalHom E) σ).toRingEquiv.toRingHom
        (artinSchreierWittRootInField p K n x) -
          artinSchreierWittRootInField p K n x) = _
  rw [map_sub, hroot]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  rw [truncatedWittMap_coeff, truncatedWittMap_coeff, truncatedWittMap_coeff]
  change E.subtype
      (((AlgEquiv.restrictNormalHom E) σ)
        ((artinSchreierWittRootInField p K n x).coeff i)) =
    σ (E.subtype ((artinSchreierWittRootInField p K n x).coeff i))
  exact (AlgEquiv.restrictNormal_commutes σ E
    ((artinSchreierWittRootInField p K n x).coeff i))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ambient_character_add
    (x y : TruncatedWittVector p n K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    artinSchreierWittCharacter p K n (x + y)
      ((AlgEquiv.restrictNormalHom
        (artinSchreierWittRootField p K n (x + y))) σ) =
      artinSchreierWittCharacter p K n x
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n x)) σ) +
      artinSchreierWittCharacter p K n y
        ((AlgEquiv.restrictNormalHom
          (artinSchreierWittRootField p K n y)) σ) := by
  apply primeFieldTruncatedWittMap_injective p n (AlgebraicClosure K)
  rw [map_add, ambient_character_spec, ambient_character_spec,
    ambient_character_spec]
  exact ambient_displacement_add n x y σ

end
end NT0349Partial

#print axioms NT0349Partial.property_one
#print axioms NT0349Partial.property_three
#print axioms NT0349Partial.property_four
#print axioms NT0349Partial.property_five_forward
#print axioms NT0349Partial.property_five_reverse
#print axioms NT0349Partial.coboundary_root_field_eq_bot
#print axioms NT0349Partial.property_five
#print axioms NT0349Partial.property_six_reverse
#print axioms NT0349Partial.property_six_norm_reduction
#print axioms NT0349Partial.property_six_of_norm_intersection
#print axioms NT0349Partial.additive_root_comparison
#print axioms NT0349Partial.additive_root_field_le
#print axioms NT0349Partial.ambient_displacement_add
#print axioms NT0349Partial.abelianGalois_sup
#print axioms NT0349Partial.separable_image_le
#print axioms NT0349Partial.additive_common_root_field_isAbelianGalois
#print axioms NT0349Partial.separable_image_isAbelianGalois
#print axioms NT0349Partial.ambient_character_spec
#print axioms NT0349Partial.ambient_character_add


end NT0349Inline_nt0349_partial


/-! ===== inlined from `NT0349ArtinTowerRestrict.lean` ===== -/

section NT0349Inline_NT0349ArtinTowerRestrict

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000

/-! The tower restriction of the concrete local abelian Artin map,
copy-inlined from `solutions/Neukirch_ANT_V_1_Ex3.lean` (the NT-0347 chain),
inside the NT0349 scratch namespace. -/

namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) =
      concreteFiniteQuotientEquivGal K E E.val
        (QuotientGroup.mk σ) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val ((AlgEquiv.restrictNormalHom E)
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) x) =
      F.val ((concreteFiniteQuotientEquivGal K F F.val
        (QuotientGroup.mk σ))
          (IntermediateField.inclusion hEF x)) :=
            congrArg F.val (AlgEquiv.restrictNormal_commutes
              (concreteFiniteQuotientEquivGal K F F.val
                (QuotientGroup.mk σ)) E x)
    _ = σ.1 (F.val (IntermediateField.inclusion hEF x)) :=
      ClassFormation.concreteFiniteQuotientEquivGal_mk_apply
        K F F.val σ (IntermediateField.inclusion hEF x)
    _ = σ.1 (E.val x) := rfl
    _ = E.val ((concreteFiniteQuotientEquivGal K E E.val
          (QuotientGroup.mk σ)) x) :=
      (ClassFormation.concreteFiniteQuotientEquivGal_mk_apply K E E.val σ x).symm

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation

theorem concreteExtension_field_le
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    (concreteFiniteAbstractExtension K F F.val).field.toSubgroup ≤
      (concreteFiniteAbstractExtension K E E.val).field.toSubgroup := by
  change
    (concreteClosedFixingSubgroup K (AlgHom.fieldRange F.val)).toSubgroup ≤
      (concreteClosedFixingSubgroup K (AlgHom.fieldRange E.val)).toSubgroup
  simp only [IntermediateField.fieldRange_val]
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

theorem commGroup_abelianizationCongr_of
    {G H : Type*} [Group G] [CommGroup H]
    (q : G ≃* H) (x : G) :
    (Abelianization.equivOfComm (H := H)).symm
        (q.abelianizationCongr (Abelianization.of x)) = q x := by
  exact
    (congrArg (Abelianization.equivOfComm (H := H)).symm
      (abelianizationCongr_of q x)).trans
      ((Abelianization.equivOfComm (H := H)).symm_apply_apply (q x))

end NT0349Scratch


set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  let B := concreteAbsoluteBase K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let qE := concreteFiniteQuotientEquivGal K E E.val
  let qF := concreteFiniteQuotientEquivGal K F F.val
  have hrestriction :
      normResidueNaturalityAbelianizedRestriction
          B B EE.field EF.field EE.below EF.below le_rfl
          (concreteExtension_field_le K E F hEF)
          (Abelianization.of (QuotientGroup.mk σ)) =
        Abelianization.of (QuotientGroup.mk σ) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      B B EE.field EF.field EE.below EF.below le_rfl
      (concreteExtension_field_le K E F hEF) σ
  calc
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          (qF.abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      AlgEquiv.restrictNormalHom E (qF (QuotientGroup.mk σ)) :=
      congrArg (AlgEquiv.restrictNormalHom E)
        (commGroup_abelianizationCongr_of qF (QuotientGroup.mk σ))
    _ = qE (QuotientGroup.mk σ) :=
      concreteQuotient_restrict_mk K E F hEF σ
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (Abelianization.of (QuotientGroup.mk σ))) :=
      (commGroup_abelianizationCongr_of qE (QuotientGroup.mk σ)).symm
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl
            (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) :=
      congrArg (fun w =>
        (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
          (qE.abelianizationCongr w)) hrestriction.symm

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (z : Abelianization
      (concreteFiniteAbstractExtension K F F.val).extensionQuotient) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr z)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF) z)) := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  exact concreteQuotient_abelianized_restrict_mk K E F hEF σ

end NT0349Scratch


namespace NT0349Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

theorem concreteLocalAbelianArtinHom_restrict
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (a : Kˣ) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        (concreteLocalAbelianArtinHom K F F.val a) =
      concreteLocalAbelianArtinHom K E E.val a := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
    (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
  let B := concreteAbsoluteBase K
  let A := concreteAbsoluteUnits K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EF.field EF.below).Normal := EF.normal
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) := EE.finite
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below) := EF.finite
  let xE := finiteNormClass A B EE.field EE.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  let xF := finiteNormClass A B EF.field EF.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  have hFE : EF.field.toSubgroup ≤ EE.field.toSubgroup :=
    concreteExtension_field_le K E F hEF
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext σ
      constructor
      · intro _
        trivial
      · intro _
        exact σ.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) := {
    field := concreteFiniteAbstractBase K
    base := concreteFiniteAbstractBase K
    below := le_rfl
    finiteQuotient := hBBFinite }
  letI : (extensionSubgroup T.base.field EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup T.field.field EF.field EF.below).Normal := EF.normal
  letI : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := EE.finite
  letI : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EF.field EF.below) := EF.finite
  have hnorm : finiteReciprocityNaturalityNormMap A
      B B EE.field EF.field EE.below EF.below le_rfl hFE xF = xE := by
    let aB := concreteBaseUnitsEquivFixed K (Additive.ofMul a)
    have hmap := finiteReciprocityNaturalityNormMap_finiteNormClass
      A B B EE.field EF.field EE.below EF.below le_rfl hFE aB
    exact hmap.trans (congrArg
      (finiteNormClass A B EE.field EE.below)
      (relativeNorm_self A B aB))
  have hraw := D.normResidueNaturality_norm_restriction
    A v hcf T EE.field EF.field EE.below EF.below hFE
  have hrawa := DFunLike.congr_fun hraw xF
  change _ = D.normResidueSymbol A v hcf
    (concreteFiniteAbstractBase K) EE
    (finiteReciprocityNaturalityNormMap A B B EE.field EF.field
      EE.below EF.below le_rfl hFE xF) at hrawa
  rw [hnorm] at hrawa
  let zF := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EF xF
  let zE := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
      B B EE.field EF.field EE.below EF.below le_rfl hFE
      (Additive.toMul zF) = Additive.toMul zE :=
    congrArg Additive.toMul hrawa
  change AlgEquiv.restrictNormalHom E
      ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
        ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
          (Additive.toMul zF))) =
    (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
        (Additive.toMul zE))
  calc
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl hFE
            (Additive.toMul zF))) :=
      concreteQuotient_abelianized_restrict K E F hEF (Additive.toMul zF)
    _ = _ := congrArg (fun w =>
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr w)) hz

end NT0349Scratch


namespace NT0349Scratch

end NT0349Scratch

#print axioms NT0349Scratch.concreteLocalAbelianArtinHom_restrict

namespace NT0349Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

/-- Pointwise restriction of the concrete finite quotient Galois equivalence
in an arbitrary finite abelian tower.  Ported from the recovered
`LocalReciprocity/GeneralTowerNaturality.lean`
(`towerRestrict_abstractQuotient_mk`). -/
theorem concreteFiniteQuotientEquivGal_restrictNormalHom_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (sigma : (concreteAbsoluteBase K).toSubgroup) :
    AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma)) =
      concreteFiniteQuotientEquivGal K E
        (iL.comp (IsScalarTower.toAlgHom K E L))
        (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma)) := by
  let iE := iL.comp (IsScalarTower.toAlgHom K E L)
  apply AlgEquiv.ext
  intro x
  apply iE.injective
  calc
    iE ((AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))) x) =
        iL ((concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))
          (algebraMap E L x)) := by
      change
        iL (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))) x)) =
          iL ((concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma))
            (algebraMap E L x))
      exact congrArg iL
        (AlgEquiv.restrictNormal_commutes
          (concreteFiniteQuotientEquivGal K L iL (QuotientGroup.mk' _ sigma)) E x)
    _ = sigma.1 (iL (algebraMap E L x)) :=
      concreteFiniteQuotientEquivGal_mk_apply K L iL sigma (algebraMap E L x)
    _ = sigma.1 (iE x) := rfl
    _ = iE ((concreteFiniteQuotientEquivGal K E iE
          (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))) x) :=
      (concreteFiniteQuotientEquivGal_mk_apply K E iE
        (Subgroup.inclusion le_rfl sigma) x).symm

/-- Restriction of abelianized finite quotients computes to the abstract
norm-residue restriction, in an arbitrary finite abelian tower.  Ported from
the recovered reference (`towerRestrict_abstractAbelianization`). -/
theorem concreteQuotient_abelianized_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (z : Abelianization
      (concreteFiniteAbstractExtension K L iL).extensionQuotient) :
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          ((concreteFiniteQuotientEquivGal K L iL).abelianizationCongr z)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E
          (iL.comp (IsScalarTower.toAlgHom K E L))).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E
              (iL.comp (IsScalarTower.toAlgHom K E L))).field
            (concreteFiniteAbstractExtension K L iL).field
            (concreteFiniteAbstractExtension K E
              (iL.comp (IsScalarTower.toAlgHom K E L))).below
            (concreteFiniteAbstractExtension K L iL).below
            le_rfl
            (by
              change (AlgHom.fieldRange iL).fixingSubgroup ≤
                (AlgHom.fieldRange
                  (iL.comp (IsScalarTower.toAlgHom K E L))).fixingSubgroup
              apply IntermediateField.fixingSubgroup_le
              intro x hx
              obtain ⟨y, rfl⟩ := hx
              exact ⟨algebraMap E L y, rfl⟩)
            z)) := by
  let B := concreteAbsoluteBase K
  let EE := concreteFiniteAbstractExtension K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let EL := concreteFiniteAbstractExtension K L iL
  let qE := concreteFiniteQuotientEquivGal K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let qL := concreteFiniteQuotientEquivGal K L iL
  let : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  let : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr
            (Abelianization.of (QuotientGroup.mk sigma)))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            _
            (Abelianization.of (QuotientGroup.mk sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            _
            (Abelianization.of (QuotientGroup.mk sigma))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (Abelianization.of
            (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk' _ sigma)) =
      qE (QuotientGroup.mk' _ (Subgroup.inclusion le_rfl sigma))
  exact concreteFiniteQuotientEquivGal_restrictNormalHom_tower K E L iL sigma

/-- The concrete abelian local Artin map restricts along the actual Galois
restriction map in an arbitrary finite abelian tower, for embeddings into the
chosen separable closure.  Ported from the recovered reference
(`concreteNormResidueAutomorphism_restrict_tower` at the Artin level). -/
theorem concreteAbelianArtinHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K))
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E (concreteAbelianArtinHom K L iL D v hcf a) =
      concreteAbelianArtinHom K E (iL.comp (IsScalarTower.toAlgHom K E L))
        D v hcf a := by
  let B := concreteAbsoluteBase K
  let BF := concreteFiniteAbstractBase K
  let EE := concreteFiniteAbstractExtension K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let EL := concreteFiniteAbstractExtension K L iL
  let qE := concreteFiniteQuotientEquivGal K E
    (iL.comp (IsScalarTower.toAlgHom K E L))
  let qL := concreteFiniteQuotientEquivGal K L iL
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) := EE.finite
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below) := EL.finite
  let xE := finiteNormClass (concreteAbsoluteUnits K) B EE.field EE.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  let xL := finiteNormClass (concreteAbsoluteUnits K) B EL.field EL.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  have hLE : EL.field.toSubgroup ≤ EE.field.toSubgroup := by
    change (AlgHom.fieldRange iL).fixingSubgroup ≤
      (AlgHom.fieldRange (iL.comp (IsScalarTower.toAlgHom K E L))).fixingSubgroup
    apply IntermediateField.fixingSubgroup_le
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨algebraMap E L y, rfl⟩
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  letI : (extensionSubgroup T.base.field EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup T.field.field EL.field EL.below).Normal := EL.normal
  letI : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := EE.finite
  letI : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EL.field EL.below) := EL.finite
  have hnorm : finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL = xE := by
    dsimp only [xL, xE]
    rw [finiteReciprocityNaturalityNormMap_finiteNormClass,
      relativeNorm_self]
  have hraw := D.normResidueNaturality_norm_restriction
    (concreteAbsoluteUnits K) v hcf
    T EE.field EL.field EE.below EL.below hLE
  have hrawa := DFunLike.congr_fun hraw xL
  change _ =
    D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL) at hrawa
  rw [hnorm] at hrawa
  let zL := D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EL xL
  let zE := D.normResidueSymbol (concreteAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl hLE
        (Additive.toMul zL) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  change
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr (Additive.toMul zE))
  calc
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl hLE
            (Additive.toMul zL))) :=
      concreteQuotient_abelianized_restrict_tower K E L iL (Additive.toMul zL)
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
          (qE.abelianizationCongr w)) hz

/-- The actual finite abelian local Artin maps commute with the genuine
restriction homomorphism in every finite abelian tower `K ⊂ E ⊂ L`. -/
theorem concreteLocalAbelianArtinHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K) :
    (AlgEquiv.restrictNormalHom E).comp
        (concreteLocalAbelianArtinHom K L iL) =
      concreteLocalAbelianArtinHom K E
        (iL.comp (IsScalarTower.toAlgHom K E L)) := by
  apply MonoidHom.ext
  intro a
  exact concreteAbelianArtinHom_restrict_tower K E L iL
    (localResidueDatum K) (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K) a

end NT0349Scratch

#print axioms NT0349Scratch.concreteLocalAbelianArtinHom_restrict_tower


end NT0349Inline_NT0349ArtinTowerRestrict


/-! ===== inlined from `NT0349ActualCharacterRealization.lean` ===== -/

section NT0349Inline_NT0349ActualCharacterRealization

set_option maxHeartbeats 1000000

/-!
Auxiliary continuous-character separation for NT0349. The uniformizer
decomposition arguments below are adapted from N. Yamaguchi's
`ValuedFieldTheory/LocalField/NonarchimedeanLocalField/MultiplicativeDecomposition.lean`.
This scratch file is not a proof of clause (vi): the realization of a
separating character by an actual ASW norm symbol remains open.
-/

namespace NT0349PowerSeparation

open ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open scoped Pointwise

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open ValuativeRel
open scoped ValuativeRel

theorem power_range_closed (m : ℕ) (hm : m ≠ 0) :
    IsClosed {a : Kˣ | ∃ b : Kˣ, b ^ m = a} := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v : Valuation K (ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  haveI : WeaklyLocallyCompactSpace K := inferInstance
  letI : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hclosed : IsClosed (Set.range (fun x : K => x ^ m)) := by
    simpa only [Set.image_univ] using
      (isClosedMap_pow K m) Set.univ isClosed_univ
  have hpre : {a : Kˣ | ∃ b : Kˣ, b ^ m = a} =
      (fun a : Kˣ => (a : K)) ⁻¹' Set.range (fun x : K => x ^ m) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(b : K), by simp⟩
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        intro h0
        apply Units.ne_zero a
        change b ^ m = (a : K) at hb
        rw [h0, zero_pow hm] at hb
        exact hb.symm
      refine ⟨Units.mk0 b hb0, ?_⟩
      apply Units.ext
      exact hb
  rw [hpre]
  exact hclosed.preimage Units.continuous_val


theorem power_range_closed_alt (m : ℕ) (hm : m ≠ 0) :
    IsClosed {a : Kˣ | ∃ b : Kˣ, b ^ m = a} :=
  power_range_closed K m hm

theorem local_field_totally_disconnected : TotallyDisconnectedSpace K := by
  haveI : T2Space K := by
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    let r := (ValuativeRel.valuation K).restrict x
    refine ⟨{y : K | (ValuativeRel.valuation K).restrict y < r}, ?_, ?_⟩
    · exact ((ValuativeRel.valuation K).isOpen_ball r).mem_nhds
        (by simpa [r, zero_lt_iff, ValuativeRel.valuation_eq_zero_iff] using hx)
    · simp [r]
  haveI : TotallySeparatedSpace K := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro x y hxy
    let r := (ValuativeRel.valuation K).restrict (y - x)
    refine ⟨{z : K | (ValuativeRel.valuation K).restrict (z - x) < r}, ?_, ?_, ?_⟩
    · change IsClopen
        ((fun z : K => z - x) ⁻¹'
          {w : K | (ValuativeRel.valuation K).restrict w < r})
      exact ((ValuativeRel.valuation K).isClopen_ball r).preimage
        (continuous_id.sub continuous_const)
    · have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
      simpa [r, zero_lt_iff, ValuativeRel.valuation_eq_zero_iff] using hyx
    · simp [r]
  infer_instance


theorem unit_profinite : CompactSpace 𝒪[K]ˣ := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v : Valuation K (ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  letI : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  haveI : CompactSpace 𝒪[K] := by infer_instance
  letI : CompactSpace (𝒪[K] × (𝒪[K])ᵐᵒᵖ) := inferInstance
  have hclosed : IsClosed (Set.range (Units.embedProduct 𝒪[K])) := by
    have hrange : Set.range (Units.embedProduct 𝒪[K]) =
        {z : 𝒪[K] × (𝒪[K])ᵐᵒᵖ | z.1 * MulOpposite.unop z.2 = 1 ∧
          MulOpposite.unop z.2 * z.1 = 1} := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        simp [Units.embedProduct_apply]
      · intro hz
        let u : 𝒪[K]ˣ :=
          ⟨z.1, MulOpposite.unop z.2, hz.1, hz.2⟩
        refine ⟨u, ?_⟩
        apply Prod.ext
        · rfl
        · exact (MulOpposite.op_unop z.2).symm
    rw [hrange]
    have hfst : Continuous (fun z : 𝒪[K] × (𝒪[K])ᵐᵒᵖ => z.1) := continuous_fst
    have hsnd : Continuous (fun z : 𝒪[K] × (𝒪[K])ᵐᵒᵖ => MulOpposite.unop z.2) :=
      (MulOpposite.opHomeomorph : 𝒪[K] ≃ₜ (𝒪[K])ᵐᵒᵖ).symm.continuous.comp
        continuous_snd
    exact (isClosed_eq (hfst.mul hsnd) continuous_const).inter
      (isClosed_eq (hsnd.mul hfst) continuous_const)
  let he : Topology.IsClosedEmbedding (Units.embedProduct 𝒪[K]) :=
    ⟨Units.isEmbedding_embedProduct, hclosed⟩
  exact he.compactSpace

theorem unit_exists_finite_quotient_separating_nonpower
    (m : ℕ) (_hm : m ≠ 0) (a : 𝒪[K]ˣ)
    (ha : ¬∃ b : 𝒪[K]ˣ, b ^ m = a) :
    ∃ N : OpenNormalSubgroup 𝒪[K]ˣ,
      ∀ b : 𝒪[K]ˣ, QuotientGroup.mk a ≠
        (QuotientGroup.mk b : 𝒪[K]ˣ ⧸ N.toSubgroup) ^ m := by
  letI : CompactSpace 𝒪[K]ˣ := unit_profinite K
  letI : T2Space K := by
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    let r := (ValuativeRel.valuation K).restrict x
    refine ⟨{y : K | (ValuativeRel.valuation K).restrict y < r}, ?_, ?_⟩
    · exact ((ValuativeRel.valuation K).isOpen_ball r).mem_nhds
        (by simpa [r, zero_lt_iff, ValuativeRel.valuation_eq_zero_iff] using hx)
    · simp [r]
  letI : TotallyDisconnectedSpace K := local_field_totally_disconnected K
  letI : TotallyDisconnectedSpace 𝒪[K] := by
    change TotallyDisconnectedSpace {x : K // x ∈ (𝒪[K] : Set K)}
    infer_instance
  letI : TotallyDisconnectedSpace (𝒪[K])ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : 𝒪[K] ≃ₜ (𝒪[K])ᵐᵒᵖ).totallyDisconnectedSpace
  letI : TotallyDisconnectedSpace 𝒪[K]ˣ := by
    rw [← (Units.isEmbedding_embedProduct (M := 𝒪[K])).isTotallyDisconnected_range]
    exact isTotallyDisconnected_of_totallyDisconnectedSpace _
  let P : Subgroup 𝒪[K]ˣ := MonoidHom.range
    { toFun := fun b : 𝒪[K]ˣ => b ^ m
      map_one' := one_pow m
      map_mul' := by intro b c; exact mul_pow b c m }
  have hPclosed : IsClosed (P : Set 𝒪[K]ˣ) := by
    change IsClosed (Set.range (fun b : 𝒪[K]ˣ => b ^ m))
    exact (isCompact_range (continuous_pow m)).isClosed
  have haP : a ∉ P := ha
  have hUopen : IsOpen ((Set.image (fun b : 𝒪[K]ˣ => a * b) (P : Set 𝒪[K]ˣ))ᶜ) :=
    ((Homeomorph.mulLeft a).isClosedMap _ hPclosed).isOpen_compl
  have h1U : (1 : 𝒪[K]ˣ) ∈
      ((Set.image (fun b : 𝒪[K]ˣ => a * b) (P : Set 𝒪[K]ˣ))ᶜ) := by
    intro h
    obtain ⟨b, hb, hab⟩ := h
    apply haP
    have : b = a⁻¹ := by
      exact (inv_eq_iff_mul_eq_one.mpr hab).symm
    rw [this] at hb
    exact inv_mem_iff.mp hb
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U
  refine ⟨N, ?_⟩
  intro b heq
  have hmem : a * (b ^ m)⁻¹ ∈ N.toSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_pow, heq, mul_inv_cancel]
  have hbad := hN hmem
  apply hbad
  refine ⟨(b ^ m)⁻¹, ?_, ?_⟩
  · exact P.inv_mem ⟨b, rfl⟩
  · rfl

end NT0349PowerSeparation

namespace NT0349PowerSeparation

open ValuativeRel
open scoped ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem valuation_nonpower_character
    (m : ℕ) [NeZero m] (a : Kˣ)
    (ha : ((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul a) : ℤ) : ZMod m) ≠ 0) :
    ∃ χ : Kˣ →* Multiplicative (ZMod m), χ a ≠ 1 := by
  let χ : Kˣ →* Multiplicative (ZMod m) :=
    (Int.castAddHom (ZMod m)).toMultiplicative.comp
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K)
  exact ⟨χ, by exact ha⟩

theorem unit_factor_nonpower_of_val_divisible
    (m : ℕ) [NeZero m] (a : Kˣ)
    (hdiv : (m : ℤ) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul a))
    (ha : ¬∃ b : Kˣ, b ^ m = a) :
    ∃ u : 𝒪[K]ˣ, ¬∃ v : 𝒪[K]ˣ, v ^ m = u := by
  let ϖ : Kˣ := Classical.choose
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformiser K)
  have hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1 := Classical.choose_spec
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformiser K)
  let u := LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ a
  refine ⟨u, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨t, ht⟩ := hdiv
  apply ha
  refine ⟨LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K v * ϖ ^ t, ?_⟩
  rw [mul_pow, ← map_pow, hv]
  have hval : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul a) = (m : ℤ) * t := by
    simpa only [mul_comm] using ht
  rw [← zpow_natCast, ← zpow_mul, mul_comm t (m : ℤ), ← hval]
  exact LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor_mul_uniformizer_zpow K ϖ hϖ a

-- Adapted from N. Yamaguchi's MultiplicativeDecomposition.lean.
theorem valuationUnitsMulHom_continuous :
    Continuous (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K) := by
  apply IsLocallyConstant.continuous
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have hset :
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K) ⁻¹'
        {LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K x} =
        {y : Kˣ | ValuativeRel.valuation K (y : K) =
          ValuativeRel.valuation K (x : K)} := by
    ext y
    constructor
    · intro h
      have h' := congrArg
        (fun z : Multiplicative Int => (z : WithZero (Multiplicative Int))) h
      exact (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
        (by simpa [LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom] using h')
    · intro h
      have hu :
          (Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom) y =
          (Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom) x := by
        apply Units.ext
        exact h
      change
        ((@WithZero.unitsWithZeroEquiv (Multiplicative Int) _).toMonoidHom)
          ((Units.map (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidHom)
            ((Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom) y)) =
        ((@WithZero.unitsWithZeroEquiv (Multiplicative Int) _).toMonoidHom)
          ((Units.map (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidHom)
            ((Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom) x))
      rw [hu]
  rw [hset]
  have hopen :=
    (Valuation.isOpen_sphere (v := ValuativeRel.valuation K)
      (r := (ValuativeRel.valuation K).restrict (x : K))
      ((Valuation.ne_zero_iff _).mpr x.ne_zero)).preimage
      Units.continuous_val
  simpa only [Valuation.restrict_inj] using hopen

theorem uniformizerUnitFactor_one
    (ϖ : Kˣ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ 1 = 1 := by
  apply LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_injective K
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_one]
  simp

theorem uniformizerUnitFactor_mul
    (ϖ : Kˣ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) (x y : Kˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ (x * y) =
      LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ x *
      LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ y := by
  apply LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_injective K
  rw [map_mul]
  simp only [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_mul, zpow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

noncomputable def uniformizerUnitFactorMonoidHom
    (ϖ : Kˣ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) : Kˣ →* 𝒪[K]ˣ where
  toFun := LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ
  map_one' := uniformizerUnitFactor_one K ϖ hϖ
  map_mul' := uniformizerUnitFactor_mul K ϖ hϖ

theorem uniformizerUnitFactor_continuous
    (ϖ : Kˣ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) :
    Continuous (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ) := by
  have hpow : Continuous
      (fun n : Multiplicative Int => ϖ ^ Multiplicative.toAdd n) :=
    continuous_of_discreteTopology
  have hexponent : Continuous
      (fun x : Kˣ => ϖ ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)) := by
    change Continuous
      (fun x : Kˣ => ϖ ^ Multiplicative.toAdd
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K x))
    exact hpow.comp (valuationUnitsMulHom_continuous K)
  have hquotient : Continuous
      (fun x : Kˣ => x / ϖ ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)) := by
    apply (continuous_id.mul hexponent.inv).congr
    intro x
    change x * (ϖ ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x))⁻¹ =
      x / ϖ ^ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)
    rw [div_eq_mul_inv]
  change Continuous (uniformizerUnitFactorMonoidHom K ϖ hϖ)
  apply Continuous.of_coeHom_comp
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  have hval := Units.continuous_val.comp hquotient
  convert hval using 1

noncomputable def uniformizerUnitFactorContinuousMonoidHom
    (ϖ : Kˣ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) : Kˣ →ₜ* 𝒪[K]ˣ where
  toMonoidHom := uniformizerUnitFactorMonoidHom K ϖ hϖ
  continuous_toFun := uniformizerUnitFactor_continuous K ϖ hϖ

end NT0349PowerSeparation

namespace NT0349FiniteCharacter

theorem factor_through_surjective_artin
    {G A C : Type} [Group G] [Group A] [Group C]
    (f : G →* A) (hf : Function.Surjective f) (χ : G →* C)
    (hker : f.ker ≤ χ.ker) :
    ∃ ψ : A →* C, ψ.comp f = χ := by
  let e : G ⧸ f.ker ≃* A :=
    (QuotientGroup.quotientKerEquivRange f).trans
      (MulEquiv.ofBijective f.range.subtype
        ⟨f.range.subtype_injective, by
          intro a
          obtain ⟨g, rfl⟩ := hf a
          exact ⟨⟨f g, ⟨g, rfl⟩⟩, rfl⟩⟩)
  let ψ : A →* C := (QuotientGroup.lift f.ker χ hker).comp e.symm.toMonoidHom
  refine ⟨ψ, ?_⟩
  ext g
  change QuotientGroup.lift f.ker χ hker
    (e.symm (f g)) = χ g
  have he : e (QuotientGroup.mk g) = f g := rfl
  rw [← he, e.symm_apply_apply]
  exact QuotientGroup.lift_mk' f.ker hker g

theorem finite_commgroup_nonpower_character
    (G : Type) [CommGroup G] [Finite G]
    (m : ℕ) [NeZero m] (a : G)
    (ha : ¬∃ b : G, b ^ m = a) :
    ∃ χ : G →* Multiplicative (ZMod m), χ a ≠ 1 := by
  let P : Subgroup G := MonoidHom.range
    { toFun := fun b : G => b ^ m
      map_one' := one_pow m
      map_mul' := by intro b c; exact mul_pow b c m }
  let R := G ⧸ P
  have haR : (QuotientGroup.mk a : R) ≠ 1 := by
    intro h
    have haP : a ∈ P := (QuotientGroup.eq_one_iff a).mp h
    exact ha haP
  have hpow (r : R) : r ^ m = 1 := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective r
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff (b ^ m)).mpr ⟨b, rfl⟩
  letI : HasEnoughRootsOfUnity Circle (Monoid.exponent R) := inferInstance
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity R Circle haR
  let φm : R →* rootsOfUnity m Circle := {
    toFun := fun r => ⟨φ r, by
      change (φ r) ^ m = 1
      rw [← map_pow, hpow r, map_one]⟩
    map_one' := by apply Subtype.ext; exact map_one φ
    map_mul' := by intro r s; apply Subtype.ext; exact map_mul φ r s }
  letI : HasEnoughRootsOfUnity Circle m := inferInstance
  let hc : Nat.card (rootsOfUnity m Circle) = m :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle m
  let e : rootsOfUnity m Circle ≃* Multiplicative (ZMod m) := by
    let e0 := (zmodCyclicMulEquiv
      (HasEnoughRootsOfUnity.rootsOfUnity_isCyclic Circle m)).symm
    rw [hc] at e0
    exact e0
  refine ⟨e.toMonoidHom.comp (φm.comp (QuotientGroup.mk' P)), ?_⟩
  intro hχ
  have hψ : φm (QuotientGroup.mk a : R) = 1 := by
    apply e.injective
    simpa only [map_one] using hχ
  exact hφ (congrArg Subtype.val hψ)

end NT0349FiniteCharacter

namespace NT0349PowerSeparation

open ValuativeRel
open scoped ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem unit_exists_continuous_character_separating_nonpower
    (m : ℕ) [NeZero m] (a : 𝒪[K]ˣ)
    (ha : ¬∃ b : 𝒪[K]ˣ, b ^ m = a) :
    ∃ χ : 𝒪[K]ˣ →ₜ* Multiplicative (ZMod m), χ a ≠ 1 := by
  obtain ⟨N, hN⟩ :=
    unit_exists_finite_quotient_separating_nonpower K m (NeZero.ne m) a ha
  letI : CompactSpace 𝒪[K]ˣ := unit_profinite K
  letI : Finite (𝒪[K]ˣ ⧸ N.toSubgroup) :=
    N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have haQ : ¬∃ q : 𝒪[K]ˣ ⧸ N.toSubgroup,
      q ^ m = (QuotientGroup.mk a : 𝒪[K]ˣ ⧸ N.toSubgroup) := by
    rintro ⟨q, hq⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact hN b hq.symm
  obtain ⟨φ, hφ⟩ :=
    NT0349FiniteCharacter.finite_commgroup_nonpower_character
      (𝒪[K]ˣ ⧸ N.toSubgroup) m (QuotientGroup.mk a) haQ
  let ψ : 𝒪[K]ˣ →* Multiplicative (ZMod m) :=
    φ.comp (QuotientGroup.mk' N.toSubgroup)
  letI : TopologicalSpace (Multiplicative (ZMod m)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod m)) := ⟨rfl⟩
  have hkeropen : IsOpen (ψ.ker : Set 𝒪[K]ˣ) := by
    have hle : N.toSubgroup ≤ ψ.ker := by
      intro u hu
      change ψ u = 1
      change φ (QuotientGroup.mk u) = 1
      rw [(QuotientGroup.eq_one_iff u).mpr hu, map_one]
    exact Subgroup.isOpen_mono hle N.isOpen
  have hcont : Continuous ψ := by
    apply continuous_of_continuousAt_one ψ
    change Filter.Tendsto ψ (nhds 1) (nhds (ψ 1))
    rw [map_one]
    rw [nhds_discrete (Multiplicative (ZMod m)), Filter.tendsto_pure]
    simpa only [Set.mem_setOf_eq, MonoidHom.mem_ker] using
      hkeropen.mem_nhds (show (1 : 𝒪[K]ˣ) ∈ ψ.ker from ψ.ker.one_mem)
  refine ⟨⟨ψ, hcont⟩, ?_⟩
  exact hφ

theorem exists_continuous_character_separating_nonpower
    (m : ℕ) [NeZero m] (a : Kˣ)
    (ha : ¬∃ b : Kˣ, b ^ m = a) :
    ∃ χ : Kˣ →ₜ* Multiplicative (ZMod m), χ a ≠ 1 := by
  letI : TopologicalSpace (Multiplicative (ZMod m)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod m)) := ⟨rfl⟩
  by_cases hval :
      ((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul a) : ℤ) : ZMod m) = 0
  · have hdiv : (m : ℤ) ∣
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul a) := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hval
    let ϖ : Kˣ := Classical.choose
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformiser K)
    have hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul ϖ) = 1 := Classical.choose_spec
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformiser K)
    let u := LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K ϖ hϖ a
    have hu : ¬∃ v : 𝒪[K]ˣ, v ^ m = u := by
      rintro ⟨v, hv⟩
      obtain ⟨t, ht⟩ := hdiv
      apply ha
      refine ⟨LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K v *
        ϖ ^ t, ?_⟩
      rw [mul_pow, ← map_pow, hv]
      have hval : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul a) = (m : ℤ) * t := by
        simpa only [mul_comm] using ht
      rw [← zpow_natCast, ← zpow_mul, mul_comm t (m : ℤ), ← hval]
      exact LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor_mul_uniformizer_zpow K ϖ hϖ a
    obtain ⟨ψ, hψ⟩ := unit_exists_continuous_character_separating_nonpower K m u hu
    let χ := ψ.comp (uniformizerUnitFactorContinuousMonoidHom K ϖ hϖ)
    exact ⟨χ, hψ⟩
  · let ψ : Kˣ →* Multiplicative (ZMod m) :=
      (Int.castAddHom (ZMod m)).toMultiplicative.comp
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K)
    have hψ : ψ a ≠ 1 := by
      change Multiplicative.ofAdd
        (((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul a) : ℤ) : ZMod m)) ≠ 1
      exact hval
    let χ : Kˣ →ₜ* Multiplicative (ZMod m) :=
      { toMonoidHom := ψ
        continuous_toFun := by
          apply continuous_of_continuousAt_one ψ
          change Filter.Tendsto ψ (nhds 1) (nhds (ψ 1))
          rw [map_one, nhds_discrete (Multiplicative (ZMod m)), Filter.tendsto_pure]
          have hvcont := valuationUnitsMulHom_continuous K
          have hkeropen : IsOpen (ψ.ker : Set Kˣ) := by
            let f : Multiplicative Int → Multiplicative (ZMod m) :=
              (Int.castAddHom (ZMod m)).toMultiplicative
            have hset : (ψ.ker : Set Kˣ) =
                (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K) ⁻¹'
                  {z : Multiplicative Int | f z = 1} := by
              ext x
              simp only [Set.mem_preimage, Set.mem_setOf_eq]
              change ψ x = 1 ↔ f
                (LocalFieldTheory.IsNonarchimedeanLocalField.valuationUnitsMulHom K x) = 1
              rfl
            rw [hset]
            exact (isOpen_discrete _).preimage hvcont
          simpa only [Set.mem_setOf_eq, MonoidHom.mem_ker] using
            hkeropen.mem_nhds (show (1 : Kˣ) ∈ ψ.ker from ψ.ker.one_mem) }
    exact ⟨χ, hψ⟩

theorem exists_open_finite_index_subgroup_separating_nonpower
    (m : ℕ) [NeZero m] (a : Kˣ)
    (ha : ¬∃ b : Kˣ, b ^ m = a) :
    ∃ H : Subgroup Kˣ,
      H.FiniteIndex ∧ IsOpen (H : Set Kˣ) ∧
      a ∉ H ∧ (∀ b : Kˣ, b ^ m ∈ H) := by
  obtain ⟨χ, hχ⟩ := exists_continuous_character_separating_nonpower K m a ha
  let H := χ.toMonoidHom.ker
  have hfinite : H.FiniteIndex := by
    letI : Finite (Multiplicative (ZMod m)) := inferInstance
    exact Subgroup.finiteIndex_ker χ.toMonoidHom
  have hopen : IsOpen (H : Set Kˣ) := by
    change IsOpen {x : Kˣ | χ x = 1}
    exact (isOpen_discrete {1}).preimage χ.continuous
  refine ⟨H, hfinite, hopen, ?_, ?_⟩
  · exact hχ
  · intro b
    change χ (b ^ m) = 1
    rw [map_pow]
    have hpow : ∀ z : Multiplicative (ZMod m), z ^ m = 1 := by
      intro z
      simpa [Fintype.card_multiplicative, ZMod.card] using
        (pow_card_eq_one (x := z))
    exact hpow (χ b)

theorem exists_principal_unit_level_inside
    (H : Subgroup 𝒪[K]ˣ)
    (hH : IsOpen (H : Set 𝒪[K]ˣ)) :
    ∃ n : ℕ, LocalFieldTheory.principalUnits K n ≤ H := by
  by_contra hnot
  have hnot' : ∀ n : ℕ, ¬ LocalFieldTheory.principalUnits K n ≤ H := by
    intro n hn
    exact hnot ⟨n, hn⟩
  have hforall : ∀ n : ℕ,
      ∃ u : 𝒪[K]ˣ, u ∈ LocalFieldTheory.principalUnits K n ∧ u ∉ H := by
    intro n
    obtain ⟨u, hu, hnotu⟩ := Set.not_subset.mp (hnot' n)
    exact ⟨u, hu, hnotu⟩
  let u : ℕ → 𝒪[K]ˣ := fun n => Classical.choose (hforall n)
  have hu : ∀ n, u n ∈ LocalFieldTheory.principalUnits K n :=
    fun n => (Classical.choose_spec (hforall n)).1
  have hnotu : ∀ n, u n ∉ H :=
    fun n => (Classical.choose_spec (hforall n)).2
  have hconv : Filter.Tendsto u Filter.atTop (nhds (1 : 𝒪[K]ˣ)) := by
    have hconv0 : Filter.Tendsto (fun n => ((u n : 𝒪[K]ˣ) : 𝒪[K]) - 1)
        Filter.atTop (nhds (0 : 𝒪[K])) := by
      apply Filter.tendsto_def.mpr
      intro s hs
      obtain ⟨N, hN⟩ :=
        LocalFieldTheory.exists_maximalIdeal_pow_subset_nhds_zero K s hs
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      apply hN
      have humem := (LocalFieldTheory.mem_principalUnits_iff K (u n) n).mp (hu n)
      exact Ideal.pow_le_pow_right hn humem
    have hval : Filter.Tendsto (fun n => ((u n : 𝒪[K]ˣ) : 𝒪[K]))
        Filter.atTop (nhds (1 : 𝒪[K])) := by
      convert hconv0.add_const 1 using 1
      · funext n
        ring
      · ring
    have hinv : Filter.Tendsto (fun n => (((u n)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]))
        Filter.atTop (nhds (1 : 𝒪[K])) := by
      have hconvinv0 : Filter.Tendsto
          (fun n => (((u n)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1)
          Filter.atTop (nhds (0 : 𝒪[K])) := by
        apply Filter.tendsto_def.mpr
        intro s hs
        obtain ⟨N, hN⟩ :=
          LocalFieldTheory.exists_maximalIdeal_pow_subset_nhds_zero K s hs
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        apply hN
        have humem := (LocalFieldTheory.mem_principalUnits_iff K ((u n)⁻¹) n).mp
          ((LocalFieldTheory.principalUnits K n).inv_mem (hu n))
        exact Ideal.pow_le_pow_right hn humem
      convert hconvinv0.add_const 1 using 1
      · funext n
        ring
      · ring
    have hprod : Filter.Tendsto
        (fun n => Units.embedProduct 𝒪[K] (u n)) Filter.atTop
        (nhds (Units.embedProduct 𝒪[K] 1)) := by
      simp only [Units.embedProduct_apply]
      rw [nhds_prod_eq]
      apply Filter.Tendsto.prodMk
      · exact hval
      · exact (MulOpposite.opHomeomorph : 𝒪[K] ≃ₜ (𝒪[K])ᵐᵒᵖ).continuous.continuousAt.tendsto.comp
          (by simpa using hinv)
    exact (Units.isEmbedding_embedProduct (M := 𝒪[K])).tendsto_nhds_iff.mpr hprod
  have hevent : ∀ᶠ n in Filter.atTop, u n ∈ H :=
    hconv.eventually (hH.mem_nhds H.one_mem)
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hevent
  exact hnotu n hn

noncomputable def fieldPrincipalUnits (n : ℕ) : Subgroup Kˣ :=
  (LocalFieldTheory.principalUnits K n).map
    (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K)

noncomputable def uniformizerPrincipalSubgroup
    (ϖ : Kˣ) (d n : ℕ) : Subgroup Kˣ :=
  Subgroup.zpowers (ϖ ^ d) ⊔ fieldPrincipalUnits K n

def valuationDivisibleSubgroup (d : ℕ) : Subgroup Kˣ where
  carrier := {a | (d : ℤ) ∣
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul a)}
  one_mem' := by
    change (d : ℤ) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (1 : Kˣ))
    rw [show Additive.ofMul (1 : Kˣ) = (0 : Additive Kˣ) by rfl, map_zero]
    exact dvd_zero (d : ℤ)
  mul_mem' := by
    intro a b ha hb
    change (d : ℤ) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (a * b))
    rw [show Additive.ofMul (a * b) =
      Additive.ofMul a + Additive.ofMul b by rfl, map_add]
    exact dvd_add ha hb
  inv_mem' := by
    intro a ha
    change (d : ℤ) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul a⁻¹)
    rw [show Additive.ofMul a⁻¹ = -(Additive.ofMul a) by rfl, map_neg]
    exact dvd_neg.mpr ha

theorem valuationDivisible_inf_uniformizerPrincipal_le
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) :
    valuationDivisibleSubgroup K d ⊓
      uniformizerPrincipalSubgroup K ϖ 1 n ≤
      uniformizerPrincipalSubgroup K ϖ d n := by
  intro x hx
  rcases Subgroup.mem_sup.mp hx.2 with ⟨y, hy, z, hz, hyz⟩
  rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, hky⟩
  have hky' : ϖ ^ k = y := by simpa using hky
  obtain ⟨u, hu, huz⟩ := hz
  have hvz : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul z) = 0 := by
    rw [← huz]
    exact LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits K u
  have hvx : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul x) = k := by
    calc
      _ = LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul (y * z)) := congrArg _ hyz.symm
      _ = LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul y) +
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
              (Additive.ofMul z) := by
        rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_mul]
      _ = k := by
        rw [← hky', hvz,
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_zpow,
          hϖ]
        ring
  obtain ⟨t, ht⟩ := show (d : ℤ) ∣ k from hvx ▸ hx.1
  apply Subgroup.mem_sup.mpr
  refine ⟨y, ?_, z, ?_, hyz⟩
  · rw [← hky', Subgroup.mem_zpowers_iff]
    refine ⟨t, ?_⟩
    calc
      (ϖ ^ d) ^ t = (ϖ ^ (d : ℤ)) ^ t := by rw [zpow_natCast]
      _ = ϖ ^ ((d : ℤ) * t) := by rw [zpow_mul]
      _ = ϖ ^ k := by rw [← ht]
  · exact ⟨u, hu, huz⟩

theorem exists_fieldPrincipalUnits_le_of_isOpen
    (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ)) :
    ∃ n : ℕ, fieldPrincipalUnits K n ≤ H := by
  let φ := LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K
  have hcont : Continuous φ := by
    exact Units.continuous_map (continuous_subtype_val :
      Continuous (algebraMap 𝒪[K] K))
  have hopen : IsOpen ((H.comap φ : Subgroup 𝒪[K]ˣ) : Set 𝒪[K]ˣ) := by
    exact hH.preimage hcont
  obtain ⟨n, hn⟩ := exists_principal_unit_level_inside K (H.comap φ) hopen
  refine ⟨n, ?_⟩
  rintro x ⟨u, hu, rfl⟩
  exact hn hu

theorem exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hH : IsOpen (H : Set Kˣ)) :
    ∃ (ϖ : Kˣ) (d n : ℕ),
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul ϖ) = 1 ∧
      0 < d ∧
      uniformizerPrincipalSubgroup K ϖ d n ≤ H := by
  obtain ⟨ϖ, hϖ⟩ :=
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformiser K
  obtain ⟨n, hn⟩ := exists_fieldPrincipalUnits_le_of_isOpen K H hH
  let d := H.index
  have hd : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨ϖ, d, n, hϖ, hd, ?_⟩
  change Subgroup.zpowers (ϖ ^ d) ⊔ fieldPrincipalUnits K n ≤ H
  apply sup_le
  · exact (Subgroup.zpowers_le).2 (H.pow_index_mem ϖ)
  · exact hn

end NT0349PowerSeparation

#print axioms NT0349PowerSeparation.exists_continuous_character_separating_nonpower
#print axioms NT0349PowerSeparation.exists_open_finite_index_subgroup_separating_nonpower
#print axioms NT0349FiniteCharacter.factor_through_surjective_artin
#print axioms NT0349PowerSeparation.exists_principal_unit_level_inside
#print axioms NT0349PowerSeparation.exists_fieldPrincipalUnits_le_of_isOpen
#print axioms NT0349PowerSeparation.exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex
#print axioms NT0349PowerSeparation.valuationDivisible_inf_uniformizerPrincipal_le

namespace NT0349ActualCharacterRealization
noncomputable section
open ValuativeRel
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The open finite kernel of an actual continuous unit character contains
an explicitly positive standard subgroup. This is the arithmetic input
required by the finite local existence construction. -/
theorem continuous_character_standard_kernel (m : ℕ) [NeZero m]
    (χ : Kˣ →ₜ* Multiplicative (ZMod m)) :
    ∃ (ϖ : Kˣ) (d n : ℕ),
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul ϖ) = 1 ∧ 0 < d ∧ 0 < n ∧
      NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ d n ≤ χ.toMonoidHom.ker := by
  let H := χ.toMonoidHom.ker
  letI : H.FiniteIndex := Subgroup.finiteIndex_ker χ.toMonoidHom
  have hopen : IsOpen (H : Set Kˣ) := by
    change IsOpen (χ ⁻¹' {1})
    exact (isOpen_discrete {1}).preimage χ.continuous
  obtain ⟨ϖ, d, n, hϖ, hd, hle⟩ :=
    NT0349PowerSeparation.exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex K H hopen
  refine ⟨ϖ, d, n + 1, hϖ, hd, Nat.zero_lt_succ n, ?_⟩
  apply le_trans ?_ hle
  apply sup_le_sup le_rfl
  exact Subgroup.map_mono (LocalFieldTheory.principalUnits_antitone K (Nat.le_succ n))

/-- An actual finite abelian norm containment realizes the continuous
character through the concrete finite local Artin map. -/
theorem character_factors_through_actual_artin
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (m : ℕ) [NeZero m]
    (χ : Kˣ →ₜ* Multiplicative (ZMod m))
    (hnorm : ClassFieldTheory.fieldNormSubgroup K L ≤ χ.toMonoidHom.ker) :
    ∃ ψ : (L ≃ₐ[K] L) →* Multiplicative (ZMod m),
      ψ.comp (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i) =
        χ.toMonoidHom := by
  apply NT0349FiniteCharacter.factor_through_surjective_artin
    (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i)
  · exact ClassFormation.concreteAbelianArtinHom_surjective K L i
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  · rw [show LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i =
        ClassFormation.concreteAbelianArtinHom K L i
          (LocalClassFieldTheory.localResidueDatum K)
          (LocalClassFieldTheory.concreteLocalHenselianValuation K)
          (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        from rfl,
      ClassFormation.concreteAbelianArtinHom_ker]
    exact hnorm

/-- A norm subgroup inside the character kernel yields an actual finite
Galois character that detects the chosen nonpower. -/
theorem actual_artin_character_detects
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (m : ℕ) [NeZero m]
    (χ : Kˣ →ₜ* Multiplicative (ZMod m))
    (a : Kˣ) (ha : χ a ≠ 1)
    (hnorm : ClassFieldTheory.fieldNormSubgroup K L ≤ χ.toMonoidHom.ker) :
    ∃ ψ : (L ≃ₐ[K] L) →* Multiplicative (ZMod m),
      ψ.comp (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i) =
        χ.toMonoidHom ∧
      ψ (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i a) ≠ 1 := by
  obtain ⟨ψ, hψ⟩ :=
    character_factors_through_actual_artin K L i m χ hnorm
  refine ⟨ψ, hψ, ?_⟩
  have hval := congrArg (fun f : Kˣ →* Multiplicative (ZMod m) => f a) hψ
  change ψ ((LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i) a) = χ a at hval
  exact hval.symm ▸ ha

#print axioms actual_artin_character_detects

/-- The concrete finite Artin map computes the index of the actual
norm subgroup of any finite abelian local extension. -/
theorem actual_norm_subgroup_index_eq_finrank
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K) :
    (ClassFieldTheory.fieldNormSubgroup K L).index = Module.finrank K L := by
  let f := LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i
  have hf : Function.Surjective f :=
    ClassFormation.concreteAbelianArtinHom_surjective K L i
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  have hker : f.ker = ClassFieldTheory.fieldNormSubgroup K L :=
    ClassFormation.concreteAbelianArtinHom_ker K L i
      (LocalClassFieldTheory.localResidueDatum K)
      (LocalClassFieldTheory.concreteLocalHenselianValuation K)
      (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  rw [← hker]
  have he : (Kˣ ⧸ f.ker) ≃* (L ≃ₐ[K] L) :=
    (QuotientGroup.quotientKerEquivRange f).trans
      (MulEquiv.ofBijective f.range.subtype
        ⟨f.range.subtype_injective, by
          intro a
          obtain ⟨b, rfl⟩ := hf a
          exact ⟨⟨f b, ⟨b, rfl⟩⟩, rfl⟩⟩)
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr he.toEquiv).trans (IsGalois.card_aut_eq_finrank K L)

#print axioms actual_norm_subgroup_index_eq_finrank

#print axioms character_factors_through_actual_artin

#print axioms continuous_character_standard_kernel
end
end NT0349ActualCharacterRealization


end NT0349Inline_NT0349ActualCharacterRealization


/-! ===== inlined from `NT0349ActualASWNormIntersection.lean` ===== -/

section NT0349Inline_NT0349ActualASWNormIntersection

namespace NT0349ActualASWNormIntersection
open LeanNTBench.LocalField
noncomputable section

section TruncatedVerschiebung

variable {p n : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private def truncatedConstantCoeff :
    TruncatedWittVector p (n + 1) R →+* R := by
  let f := WittVector.constantCoeff (p := p) (R := R)
  refine RingHom.liftOfRightInverse (WittVector.truncate (n + 1))
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out ⟨f, ?_⟩
  intro x hx
  have h := (WittVector.mem_ker_truncate (n + 1) x).mp hx
  exact h 0 (Nat.zero_lt_succ n)

private theorem truncatedConstantCoeff_apply
    (x : TruncatedWittVector p (n + 1) R) :
    truncatedConstantCoeff x = x.coeff ⟨0, Nat.zero_lt_succ n⟩ := by
  have h := RingHom.liftOfRightInverse_comp_apply
    (WittVector.truncate (p := p) (R := R) (n + 1))
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    (⟨WittVector.constantCoeff (p := p) (R := R), by
      intro y hy
      have h := (WittVector.mem_ker_truncate (n + 1) y).mp hy
      exact h 0 (Nat.zero_lt_succ n)⟩) x.out
  simpa [truncatedConstantCoeff] using h

private theorem truncatedConstantCoeff_surjective :
    Function.Surjective
      (truncatedConstantCoeff (p := p) (n := n) (R := R)) := by
  intro r
  refine ⟨TruncatedWittVector.mk p
    (fun i : Fin (n + 1) => if i.val = 0 then r else 0), ?_⟩
  rw [truncatedConstantCoeff_apply]
  simp

private theorem truncatedConstantCoeff_natural {S : Type} [CommRing S]
    (f : R →+* S) (x : TruncatedWittVector p (n + 1) R) :
    truncatedConstantCoeff (truncatedWittMap f x) =
      f (truncatedConstantCoeff x) := by
  rw [truncatedConstantCoeff_apply, truncatedWittMap_coeff,
    truncatedConstantCoeff_apply]

private def truncatedV (x : TruncatedWittVector p n R) :
    TruncatedWittVector p (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung x.out)

private theorem truncatedV_coeff_zero (x : TruncatedWittVector p n R) :
    (truncatedV x).coeff ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  simp [truncatedV]

private theorem truncatedV_coeff_succ (x : TruncatedWittVector p n R)
    (i : Fin n) :
    (truncatedV x).coeff ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = x.coeff i := by
  simp [truncatedV]

private theorem truncatedV_add (x y : TruncatedWittVector p n R) :
    truncatedV (x + y) = truncatedV x + truncatedV y := by
  have htrunc : WittVector.truncate n (x + y).out =
      WittVector.truncate n (x.out + y.out) := by
    change (x + y).out.truncateFun n = (x.out + y.out).truncateFun n
    rw [TruncatedWittVector.truncateFun_out,
      WittVector.truncateFun_add, TruncatedWittVector.truncateFun_out,
      TruncatedWittVector.truncateFun_out]
  have hV : WittVector.truncate (n + 1)
      (WittVector.verschiebung (x + y).out) =
      WittVector.truncate (n + 1)
        (WittVector.verschiebung (x.out + y.out)) := by
    apply TruncatedWittVector.ext
    intro i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_lt_succ hi
      have hc := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrunc
      simpa only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_succ]
        using hc
  change WittVector.truncate (n + 1) (WittVector.verschiebung (x + y).out) =
    WittVector.truncate (n + 1) (WittVector.verschiebung x.out) +
      WittVector.truncate (n + 1) (WittVector.verschiebung y.out)
  rw [hV, map_add, map_add]

private theorem truncatedV_zero :
    truncatedV (0 : TruncatedWittVector p n R) = 0 := by
  apply TruncatedWittVector.ext
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => simp [truncatedV]
  | succ j =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hi
    simpa using truncatedV_coeff_succ (p := p) (n := n)
      (x := (0 : TruncatedWittVector p n R)) ⟨j, hj⟩

private def truncatedVHom :
    TruncatedWittVector p n R →+ TruncatedWittVector p (n + 1) R where
  toFun := truncatedV
  map_zero' := truncatedV_zero
  map_add' := truncatedV_add

private theorem truncatedV_natural {S : Type} [CommRing S]
    (f : R →+* S) (x : TruncatedWittVector p n R) :
    truncatedV (truncatedWittMap f x) =
      truncatedWittMap f (truncatedV x) := by
  apply TruncatedWittVector.ext
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero =>
    simp only [truncatedV_coeff_zero, truncatedWittMap_coeff, map_zero]
  | succ j =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hi
    rw [show (⟨j + 1, hi⟩ : Fin (n + 1)) =
      ⟨(⟨j, hj⟩ : Fin n).val + 1, Nat.succ_lt_succ hj⟩ by rfl]
    rw [truncatedV_coeff_succ, truncatedWittMap_coeff,
      truncatedWittMap_coeff, truncatedV_coeff_succ]

private theorem truncatedV_frobenius [CharP R p]
    (x : TruncatedWittVector p n R) :
    truncatedV (truncatedWittFrobenius p n R x) =
      truncatedWittFrobenius p (n + 1) R (truncatedV x) := by
  apply TruncatedWittVector.ext
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero =>
    rw [show (⟨0, hi⟩ : Fin (n + 1)) =
      ⟨0, Nat.zero_lt_succ n⟩ by rfl]
    rw [truncatedV_coeff_zero, truncatedWittFrobenius_coeff,
      truncatedV_coeff_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  | succ j =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hi
    rw [show (⟨j + 1, hi⟩ : Fin (n + 1)) =
      ⟨(⟨j, hj⟩ : Fin n).val + 1, Nat.succ_lt_succ hj⟩ by rfl]
    rw [truncatedV_coeff_succ, truncatedWittFrobenius_coeff,
      truncatedWittFrobenius_coeff, truncatedV_coeff_succ]

private theorem truncatedV_artin_schreier [CharP R p]
    (x : TruncatedWittVector p n R) :
    truncatedV (truncatedArtinSchreierWitt p n R x) =
      truncatedArtinSchreierWitt p (n + 1) R (truncatedV x) := by
  change truncatedV (truncatedWittFrobenius p n R x - x) =
    truncatedWittFrobenius p (n + 1) R (truncatedV x) - truncatedV x
  change truncatedVHom (truncatedWittFrobenius p n R x - x) = _
  rw [map_sub]
  change truncatedV (truncatedWittFrobenius p n R x) - truncatedV x = _
  rw [truncatedV_frobenius]

private theorem truncatedV_injective :
    Function.Injective (truncatedV (p := p) (n := n) (R := R)) := by
  intro x y h
  ext i
  exact (truncatedV_coeff_succ x i).symm.trans
    ((congrArg (TruncatedWittVector.coeff
      ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) h).trans
      (truncatedV_coeff_succ y i))

private theorem exists_truncatedV_iff_coeff_zero
    (y : TruncatedWittVector p (n + 1) R) :
    (∃ x : TruncatedWittVector p n R, truncatedV x = y) ↔
      y.coeff ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact truncatedV_coeff_zero x
  · intro hy
    let x : TruncatedWittVector p n R :=
      TruncatedWittVector.mk p fun i => y.coeff
        ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    refine ⟨x, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · exact (truncatedV_coeff_zero x).trans hy.symm
    · intro j
      exact truncatedV_coeff_succ x j

private theorem truncatedV_exact
    (y : TruncatedWittVector p (n + 1) R) :
    y ∈ (truncatedVHom (p := p) (n := n) (R := R)).range ↔
      y ∈ RingHom.ker (truncatedConstantCoeff (p := p) (n := n) (R := R)) := by
  rw [AddMonoidHom.mem_range, RingHom.mem_ker,
    truncatedConstantCoeff_apply]
  exact exists_truncatedV_iff_coeff_zero y

private theorem truncatedVHom_injective :
    Function.Injective (truncatedVHom (p := p) (n := n) (R := R)) :=
  truncatedV_injective

private def truncatedTeich (r : R) :
    TruncatedWittVector p (n + 1) R :=
  TruncatedWittVector.mk p fun i =>
    if i.val = 0 then r else 0

private theorem truncatedTeich_coeff :
    truncatedConstantCoeff (truncatedTeich (p := p) (n := n) (R := R) r) = r := by
  rw [truncatedConstantCoeff_apply]
  simp [truncatedTeich]

private theorem truncatedTeich_natural {S : Type} [CommRing S]
    (f : R →+* S) (r : R) :
    truncatedWittMap f (truncatedTeich (p := p) (n := n) (R := R) r) =
      truncatedTeich (p := p) (n := n) (R := S) (f r) := by
  ext i
  simp only [truncatedWittMap_coeff, truncatedTeich, TruncatedWittVector.coeff_mk]
  split_ifs <;> simp

end TruncatedVerschiebung

section WittAction

variable {p n : ℕ} [Fact p.Prime]
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

private theorem truncatedWittMap_comp
    (f : R →+* S) (g : S →+* T)
    (x : TruncatedWittVector p n R) :
    truncatedWittMap g (truncatedWittMap f x) =
      truncatedWittMap (g.comp f) x := by
  ext i
  simp only [truncatedWittMap_coeff, RingHom.comp_apply]

private theorem truncatedWittMap_id
    (x : TruncatedWittVector p n R) :
    truncatedWittMap (RingHom.id R) x = x := by
  ext i
  simp only [truncatedWittMap_coeff, RingHom.id_apply]

private theorem truncatedWittMap_commutes_base
    {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (x : TruncatedWittVector p n F) :
    truncatedWittMap σ.toRingHom (truncatedWittMap (algebraMap F E) x) =
      truncatedWittMap (algebraMap F E) x := by
  ext i
  simp only [truncatedWittMap_coeff]
  exact σ.commutes _

private theorem truncatedWittMap_aut_mul
    {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ τ : E ≃ₐ[F] E) (x : TruncatedWittVector p n E) :
    truncatedWittMap (σ * τ).toRingHom x =
      truncatedWittMap σ.toRingHom
        (truncatedWittMap τ.toRingHom x) := by
  ext i
  simp only [truncatedWittMap_coeff]
  rfl

end WittAction

section WittCocycle

variable {p n : ℕ} [Fact p.Prime]
    {F E : Type} [Field F] [Field E] [Algebra F E] [CharP E p]
    [FiniteDimensional F E] [IsGalois F E]

private def IsWittCocycle (c : (E ≃ₐ[F] E) →
    TruncatedWittVector p n E) : Prop :=
  ∀ σ τ, c (σ * τ) = c σ +
    truncatedWittMap σ.toRingHom (c τ)

omit [CharP E p] [FiniteDimensional F E] [IsGalois F E] in
private theorem wittCocycle_firstCoeff
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p (n + 1) E)
    (hc : IsWittCocycle c) :
    ∀ σ τ : E ≃ₐ[F] E,
      truncatedConstantCoeff (c (σ * τ)) =
        truncatedConstantCoeff (c σ) +
          σ (truncatedConstantCoeff (c τ)) := by
  intro σ τ
  rw [hc σ τ, map_add, truncatedConstantCoeff_natural]
  rfl

end WittCocycle

section AdditiveCharacterDescent

variable {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]

/-- Additive Hilbert 90 for a general Galois cocycle, by trace averaging. -/
theorem additive_cocycle_is_displacement
    (c : (E ≃ₐ[F] E) → E)
    (hc : ∀ σ τ : E ≃ₐ[F] E, c (σ * τ) = c σ + σ (c τ)) :
    ∃ t : E, ∀ σ : E ≃ₐ[F] E, σ t - t = c σ := by
  obtain ⟨b, hb⟩ := Algebra.trace_surjective F E (1 : F)
  let t : E := -∑ σ : E ≃ₐ[F] E, c σ * σ b
  refine ⟨t, ?_⟩
  intro τ
  have hcb (σ : E ≃ₐ[F] E) :
      τ (c σ * σ b) = τ (c σ) * (τ * σ) b := by
    rw [map_mul, AlgEquiv.mul_apply]
  have hsum : ∑ σ : E ≃ₐ[F] E, τ (c σ) * (τ * σ) b =
      ∑ ρ : E ≃ₐ[F] E, τ (c (τ⁻¹ * ρ)) * ρ b := by
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    simp
  have htrace : ∑ ρ : E ≃ₐ[F] E, ρ b = 1 := by
    rw [← trace_eq_sum_automorphisms, hb, map_one]
  have hc_inv (ρ : E ≃ₐ[F] E) :
      τ (c (τ⁻¹ * ρ)) = c ρ - c τ := by
    have h := hc τ (τ⁻¹ * ρ)
    simp only [mul_inv_cancel_left] at h
    exact eq_sub_of_add_eq' h.symm
  simp only [t, map_neg, map_sum, hcb, hsum, hc_inv]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace, mul_one]
  ring

theorem witt_cocycle_firstCoeff_is_displacement
    {p n : ℕ} [Fact p.Prime]
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p (n + 1) E)
    (hc : IsWittCocycle c) :
    ∃ t : E, ∀ σ : E ≃ₐ[F] E,
      σ t - t = truncatedConstantCoeff (c σ) := by
  exact additive_cocycle_is_displacement
    (fun σ => truncatedConstantCoeff (c σ))
    (wittCocycle_firstCoeff c hc)

theorem witt_cocycle_solve_firstCoeff
    {p n : ℕ} [Fact p.Prime]
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p (n + 1) E)
    (hc : IsWittCocycle c) :
    ∃ t : E, ∀ σ : E ≃ₐ[F] E,
      c σ - (truncatedWittMap σ.toRingHom
        (truncatedTeich (p := p) (n := n) t) -
          truncatedTeich t) ∈
        (truncatedVHom (p := p) (n := n) (R := E)).range := by
  obtain ⟨t, ht⟩ := witt_cocycle_firstCoeff_is_displacement c hc
  refine ⟨t, ?_⟩
  intro σ
  rw [truncatedV_exact]
  change truncatedConstantCoeff
    (c σ - (truncatedWittMap σ.toRingHom (truncatedTeich t) -
      truncatedTeich t)) = 0
  rw [map_sub, map_sub, truncatedConstantCoeff_natural,
    truncatedTeich_coeff]
  exact sub_eq_zero.mpr (ht σ).symm

theorem witt_cocycle_solve_firstCoeff_data
    {p n : ℕ} [Fact p.Prime]
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p (n + 1) E)
    (hc : IsWittCocycle c) :
    ∃ (t : E) (d : (E ≃ₐ[F] E) → TruncatedWittVector p n E),
      ∀ σ : E ≃ₐ[F] E,
        truncatedV (d σ) =
          c σ - (truncatedWittMap σ.toRingHom
            (truncatedTeich (p := p) (n := n) t) -
              truncatedTeich t) := by
  obtain ⟨t, ht⟩ := witt_cocycle_solve_firstCoeff c hc
  have hpre (σ : E ≃ₐ[F] E) :
      ∃ z : TruncatedWittVector p n E,
        truncatedV z = c σ - (truncatedWittMap σ.toRingHom
          (truncatedTeich (p := p) (n := n) t) -
            truncatedTeich t) :=
    ht σ
  exact ⟨t, fun σ => Classical.choose (hpre σ),
    fun σ => Classical.choose_spec (hpre σ)⟩

theorem witt_cocycle_solve_firstCoeff_cocycle
    {p n : ℕ} [Fact p.Prime]
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p (n + 1) E)
    (hc : IsWittCocycle c) :
    ∃ (t : E) (d : (E ≃ₐ[F] E) → TruncatedWittVector p n E),
      IsWittCocycle d ∧
      ∀ σ : E ≃ₐ[F] E,
        truncatedV (d σ) =
          c σ - (truncatedWittMap σ.toRingHom
            (truncatedTeich (p := p) (n := n) t) -
              truncatedTeich t) := by
  obtain ⟨t, d, hd⟩ := witt_cocycle_solve_firstCoeff_data c hc
  refine ⟨t, d, ?_, hd⟩
  intro σ τ
  apply truncatedV_injective
  rw [truncatedV_add, truncatedV_natural, hd, hd, hd]
  rw [hc σ τ, truncatedWittMap_aut_mul σ τ (truncatedTeich t)]
  simp only [map_sub]
  abel

theorem witt_cocycle_is_displacement
    {p : ℕ} [Fact p.Prime] (n : ℕ)
    (c : (E ≃ₐ[F] E) → TruncatedWittVector p n E)
    (hc : IsWittCocycle c) :
    ∃ t : TruncatedWittVector p n E,
      ∀ σ : E ≃ₐ[F] E,
        truncatedWittMap σ.toRingHom t - t = c σ := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ
    apply TruncatedWittVector.ext
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨t₀, d, hdc, hd⟩ :=
      witt_cocycle_solve_firstCoeff_cocycle c hc
    obtain ⟨u, hu⟩ := ih d hdc
    refine ⟨truncatedTeich (p := p) (n := n) t₀ + truncatedV u, ?_⟩
    intro σ
    have hV := congrArg (truncatedV (p := p) (n := n) (R := E)) (hu σ)
    have hV' : truncatedWittMap σ.toRingHom (truncatedV u) -
        truncatedV u = truncatedV (d σ) := by
      change truncatedVHom
        (truncatedWittMap σ.toRingHom u - u) = _ at hV
      rw [map_sub] at hV
      change truncatedV (truncatedWittMap σ.toRingHom u) -
        truncatedV u = _ at hV
      rw [truncatedV_natural] at hV
      exact hV
    rw [map_add]
    calc
      truncatedWittMap σ.toRingHom (truncatedTeich t₀) +
          truncatedWittMap σ.toRingHom (truncatedV u) -
          (truncatedTeich t₀ + truncatedV u) =
        (truncatedWittMap σ.toRingHom (truncatedTeich t₀) -
          truncatedTeich t₀) +
        (truncatedWittMap σ.toRingHom (truncatedV u) -
          truncatedV u) := by abel
      _ = c σ := by rw [hV', hd σ]; abel

omit [FiniteDimensional F E] [IsGalois F E] in
theorem prime_field_witt_character_is_cocycle
    {p n : ℕ} [Fact p.Prime] [CharP E p]
    (χ : (E ≃ₐ[F] E) →* Multiplicative (primeFieldTruncatedWitt p n)) :
    IsWittCocycle (fun σ =>
      primeFieldTruncatedWittMap p n E (Multiplicative.toAdd (χ σ))) := by
  intro σ τ
  have hconst (z : primeFieldTruncatedWitt p n) :
      truncatedWittMap σ.toRingHom (primeFieldTruncatedWittMap p n E z) =
        primeFieldTruncatedWittMap p n E z := by
    have hhom : σ.toRingHom.comp (ZMod.castHom (dvd_refl p) E) =
        ZMod.castHom (dvd_refl p) E := Subsingleton.elim _ _
    ext i
    simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
    exact RingHom.congr_fun hhom (z.coeff i)
  change primeFieldTruncatedWittMap p n E
    (Multiplicative.toAdd (χ (σ * τ))) =
      primeFieldTruncatedWittMap p n E (Multiplicative.toAdd (χ σ)) +
        truncatedWittMap σ.toRingHom
          (primeFieldTruncatedWittMap p n E (Multiplicative.toAdd (χ τ)))
  rw [map_mul]
  change primeFieldTruncatedWittMap p n E
    (Multiplicative.toAdd (χ σ) +
      Multiplicative.toAdd (χ τ)) = _
  rw [map_add, hconst]

theorem prime_field_witt_character_is_displacement
    {p n : ℕ} [Fact p.Prime] [CharP E p]
    (χ : (E ≃ₐ[F] E) →* Multiplicative (primeFieldTruncatedWitt p n)) :
    ∃ t : TruncatedWittVector p n E,
      ∀ σ : E ≃ₐ[F] E,
        truncatedWittMap σ.toRingHom t - t =
          primeFieldTruncatedWittMap p n E (Multiplicative.toAdd (χ σ)) := by
  exact witt_cocycle_is_displacement n _
    (prime_field_witt_character_is_cocycle χ)

theorem prime_field_witt_character_yields_asw
    {p n : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (χ : (E ≃ₐ[F] E) →* Multiplicative (primeFieldTruncatedWitt p n)) :
    ∃ (x : TruncatedWittVector p n F)
      (t : TruncatedWittVector p n E),
      truncatedArtinSchreierWitt p n E t =
        truncatedWittMap (algebraMap F E) x ∧
      ∀ σ : E ≃ₐ[F] E,
        truncatedWittMap σ.toRingHom t - t =
          primeFieldTruncatedWittMap p n E
            (Multiplicative.toAdd (χ σ)) := by
  obtain ⟨t, ht⟩ := prime_field_witt_character_is_displacement χ
  have hfixed (σ : E ≃ₐ[F] E) :
      truncatedWittMap σ.toRingHom
          (truncatedArtinSchreierWitt p n E t) =
        truncatedArtinSchreierWitt p n E t := by
    rw [truncatedWittMap_artinSchreierWitt]
    have hσt : truncatedWittMap σ.toRingHom t =
        t + primeFieldTruncatedWittMap p n E
          (Multiplicative.toAdd (χ σ)) := by
      exact eq_add_of_sub_eq' (ht σ)
    rw [hσt, map_add]
    have hker : truncatedArtinSchreierWitt p n E
        (primeFieldTruncatedWittMap p n E
          (Multiplicative.toAdd (χ σ))) = 0 :=
      (Set.ext_iff.mp (primeFieldTruncatedWittMap_range_eq_ker p n E)
        _).mp ⟨_, rfl⟩
    rw [hker, add_zero]
  have hcoord (i : Fin n) : ∃ a : F,
      algebraMap F E a =
        (truncatedArtinSchreierWitt p n E t).coeff i := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (F := F) (E := E) _).mpr
    intro σ
    simpa only [truncatedWittMap_coeff] using
      congrArg (TruncatedWittVector.coeff i) (hfixed σ)
  let x : TruncatedWittVector p n F :=
    TruncatedWittVector.mk p fun i => Classical.choose (hcoord i)
  refine ⟨x, t, ?_, ht⟩
  apply TruncatedWittVector.ext
  intro i
  simpa only [x, truncatedWittMap_coeff, TruncatedWittVector.coeff_mk]
    using (Classical.choose_spec (hcoord i)).symm

theorem prime_field_witt_character_generator
    {p n : ℕ} [Fact p.Prime] [CharP E p]
    (χ : (E ≃ₐ[F] E) →* Multiplicative (primeFieldTruncatedWitt p n))
    (hχ : Function.Injective χ) (t : TruncatedWittVector p n E)
    (ht : ∀ σ : E ≃ₐ[F] E,
      truncatedWittMap σ.toRingHom t - t =
        primeFieldTruncatedWittMap p n E
          (Multiplicative.toAdd (χ σ))) :
    IntermediateField.adjoin F (Set.range fun i : Fin n => t.coeff i) = ⊤ := by
  let M : IntermediateField F E :=
    IntermediateField.adjoin F (Set.range fun i : Fin n => t.coeff i)
  have hfix : M.fixingSubgroup = ⊥ := by
    apply le_antisymm _ bot_le
    intro σ hσ
    have hσt : truncatedWittMap σ.toRingHom t = t := by
      apply TruncatedWittVector.ext
      intro i
      have hi : t.coeff i ∈ M :=
        IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
      simpa only [truncatedWittMap_coeff] using
        (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ
          (t.coeff i) hi
    have hzero : primeFieldTruncatedWittMap p n E
        (Multiplicative.toAdd (χ σ)) = 0 := by
      rw [← ht σ, hσt, sub_self]
    have hχzero : Multiplicative.toAdd (χ σ) = 0 :=
      (primeFieldTruncatedWittMap_injective p n E)
        (hzero.trans (map_zero _).symm)
    have hσone : χ σ = 1 :=
      congrArg Multiplicative.ofAdd hχzero
    exact (Subgroup.mem_bot).mpr (hχ (by simpa using hσone))
  calc
    IntermediateField.adjoin F (Set.range fun i : Fin n => t.coeff i) = M := rfl
    _ = IntermediateField.fixedField M.fixingSubgroup :=
      (IsGalois.fixedField_fixingSubgroup M).symm
    _ = ⊤ := by rw [hfix, IntermediateField.fixedField_bot]

/-- Constant-coefficient additive Hilbert 90, using a trace-one element. -/
theorem additive_character_is_displacement
    (χ : (E ≃ₐ[F] E) →* Multiplicative F) :
    ∃ t : E, ∀ τ : E ≃ₐ[F] E,
      τ t - t = algebraMap F E (Multiplicative.toAdd (χ τ)) := by
  obtain ⟨b, hb⟩ := Algebra.trace_surjective F E (1 : F)
  let c : (E ≃ₐ[F] E) → E :=
    fun σ => algebraMap F E (Multiplicative.toAdd (χ σ))
  let t : E := -∑ σ : E ≃ₐ[F] E, c σ * σ b
  refine ⟨t, ?_⟩
  intro τ
  have hc (σ : E ≃ₐ[F] E) : c (τ * σ) = c τ + c σ := by
    simp only [c, map_mul]
    exact map_add (algebraMap F E) _ _
  have hcb (σ : E ≃ₐ[F] E) : τ (c σ * σ b) = c σ * (τ * σ) b := by
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.mul_apply]
  have hsum : ∑ σ : E ≃ₐ[F] E, c σ * (τ * σ) b =
      ∑ ρ : E ≃ₐ[F] E, c (τ⁻¹ * ρ) * ρ b := by
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    simp
  have htrace : ∑ ρ : E ≃ₐ[F] E, ρ b = 1 := by
    rw [← trace_eq_sum_automorphisms, hb, map_one]
  have hc_inv (ρ : E ≃ₐ[F] E) : c (τ⁻¹ * ρ) = c ρ - c τ := by
    have h := hc (τ⁻¹ * ρ)
    simp only [mul_inv_cancel_left] at h
    exact eq_sub_of_add_eq' h.symm
  simp only [t, map_neg, map_sum, hcb, hsum, hc_inv]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace, mul_one]
  ring

end AdditiveCharacterDescent

section ArtinSchreierCharacter

variable {p : ℕ} [Fact p.Prime]
    {F E : Type} [Field F] [Field E] [Algebra F E]
    [CharP F p] [CharP E p] [FiniteDimensional F E] [IsGalois F E]

omit [CharP F p] in
/-- A constant additive character with prime-field values comes from an
Artin--Schreier equation in the base field. -/
theorem additive_character_yields_artin_schreier
    (χ : (E ≃ₐ[F] E) →* Multiplicative F)
    (hχ : ∀ σ, (Multiplicative.toAdd (χ σ)) ^ p =
      Multiplicative.toAdd (χ σ)) :
    ∃ (x : F) (t : E), t ^ p - t = algebraMap F E x ∧
      ∀ σ : E ≃ₐ[F] E,
        σ t - t = algebraMap F E (Multiplicative.toAdd (χ σ)) := by
  obtain ⟨t, ht⟩ := additive_character_is_displacement χ
  have hfixed (σ : E ≃ₐ[F] E) : σ (t ^ p - t) = t ^ p - t := by
    have h : σ t = t + algebraMap F E (Multiplicative.toAdd (χ σ)) := by
      linear_combination ht σ
    rw [map_sub, map_pow, h, add_pow_char, ← map_pow, hχ σ]
    ring
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := F) (E := E) (t ^ p - t)).mpr hfixed
  exact ⟨x, t, hx.symm, ht⟩

theorem prime_field_character_yields_artin_schreier
    (χ : (E ≃ₐ[F] E) →* Multiplicative (ZMod p)) :
    ∃ (x : F) (t : E), t ^ p - t = algebraMap F E x ∧
      ∀ σ : E ≃ₐ[F] E,
        σ t - t = algebraMap F E ((ZMod.castHom (dvd_refl p) F)
          (Multiplicative.toAdd (χ σ))) := by
  let cast : ZMod p →+ F := (ZMod.castHom (dvd_refl p) F).toAddMonoidHom
  let χF : (E ≃ₐ[F] E) →* Multiplicative F :=
    cast.toMultiplicative.comp χ
  have hχF (σ : E ≃ₐ[F] E) : (Multiplicative.toAdd (χF σ)) ^ p =
      Multiplicative.toAdd (χF σ) := by
    change ((ZMod.castHom (dvd_refl p) F)
      (Multiplicative.toAdd (χ σ))) ^ p =
        (ZMod.castHom (dvd_refl p) F) (Multiplicative.toAdd (χ σ))
    rw [← map_pow, ZMod.pow_card]
  exact additive_character_yields_artin_schreier χF hχF

omit [CharP E p] in
theorem prime_field_character_generator
    (χ : (E ≃ₐ[F] E) →* Multiplicative (ZMod p))
    (hχ : Function.Injective χ) (t : E)
    (ht : ∀ σ : E ≃ₐ[F] E,
      σ t - t = algebraMap F E ((ZMod.castHom (dvd_refl p) F)
        (Multiplicative.toAdd (χ σ)))) :
    IntermediateField.adjoin F {t} = ⊤ := by
  have hfix : (IntermediateField.adjoin F {t}).fixingSubgroup = ⊥ := by
    apply le_antisymm _ bot_le
    intro σ hσ
    have htfix : σ t = t := by
      have h := (IntermediateField.mem_fixingSubgroup_iff
        (IntermediateField.adjoin F {t}) σ).mp hσ
        t (IntermediateField.mem_adjoin_simple_self F t)
      exact h
    have hzero : (ZMod.castHom (dvd_refl p) F)
        (Multiplicative.toAdd (χ σ)) = 0 := by
      apply (algebraMap F E).injective
      simpa [htfix] using (ht σ).symm
    have hχzero : Multiplicative.toAdd (χ σ) = 0 :=
      (ZMod.castHom (dvd_refl p) F).injective
        (hzero.trans (map_zero _).symm)
    have hσone : χ σ = 1 := by
      exact congrArg Multiplicative.ofAdd hχzero
    exact (Subgroup.mem_bot).mpr (hχ (by simpa using hσone))
  calc
    IntermediateField.adjoin F {t} = IntermediateField.fixedField
      (IntermediateField.adjoin F {t}).fixingSubgroup :=
      (IsGalois.fixedField_fixingSubgroup _).symm
    _ = ⊤ := by rw [hfix, IntermediateField.fixedField_bot]

end ArtinSchreierCharacter

section AbsoluteArtinSchreierCharacter

variable {p : ℕ} [Fact p.Prime] {F Ω : Type}
    [Field F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [CharP F p]

theorem absolute_prime_character_has_artin_schreier_generator
    (χ : H1CyclicCharactersOver F Ω p) :
    ∃ (x : F) (t : cyclicCharacterFieldOver F Ω p χ),
      t ^ p - t = algebraMap F (cyclicCharacterFieldOver F Ω p χ) x ∧
      ∀ σ : cyclicCharacterFieldOver F Ω p χ ≃ₐ[F]
          cyclicCharacterFieldOver F Ω p χ,
        σ t - t = algebraMap F (cyclicCharacterFieldOver F Ω p χ)
          ((ZMod.castHom (dvd_refl p) F)
            (Multiplicative.toAdd (cyclicCharacterFiniteOver F Ω p χ σ))) := by
  letI := cyclicCharacterFieldOver_finite F Ω p χ
  letI := cyclicCharacterFieldOver_isGalois F Ω p χ
  letI : CharP (cyclicCharacterFieldOver F Ω p χ) p :=
    charP_of_injective_algebraMap' F p
  exact prime_field_character_yields_artin_schreier
    (cyclicCharacterFiniteOver F Ω p χ)

theorem absolute_prime_character_generated_by_artin_schreier_root
    (χ : H1CyclicCharactersOver F Ω p) :
    ∃ (x : F) (t : cyclicCharacterFieldOver F Ω p χ),
      t ^ p - t = algebraMap F (cyclicCharacterFieldOver F Ω p χ) x ∧
      IntermediateField.adjoin F {t} = ⊤ := by
  letI := cyclicCharacterFieldOver_finite F Ω p χ
  letI := cyclicCharacterFieldOver_isGalois F Ω p χ
  letI : CharP (cyclicCharacterFieldOver F Ω p χ) p :=
    charP_of_injective_algebraMap' F p
  obtain ⟨x, t, ht, hχ⟩ :=
    absolute_prime_character_has_artin_schreier_generator χ
  refine ⟨x, t, ht, ?_⟩
  exact prime_field_character_generator
    (cyclicCharacterFiniteOver F Ω p χ)
    (cyclicCharacterFiniteOver_injective F Ω p χ) t hχ

theorem absolute_cyclic_p_power_character_has_asw_generator
    (n : ℕ) (χ : H1CyclicCharactersOver F Ω (p ^ n)) :
    letI : CharP (cyclicCharacterFieldOver F Ω (p ^ n) χ) p :=
      charP_of_injective_algebraMap' F p
    ∃ (x : TruncatedWittVector p n F)
      (t : TruncatedWittVector p n
        (cyclicCharacterFieldOver F Ω (p ^ n) χ)),
      truncatedArtinSchreierWitt p n
        (cyclicCharacterFieldOver F Ω (p ^ n) χ) t =
          truncatedWittMap (algebraMap F
            (cyclicCharacterFieldOver F Ω (p ^ n) χ)) x ∧
      IntermediateField.adjoin F (Set.range fun i : Fin n => t.coeff i) = ⊤ := by
  let L := cyclicCharacterFieldOver F Ω (p ^ n) χ
  letI := cyclicCharacterFieldOver_finite F Ω (p ^ n) χ
  letI := cyclicCharacterFieldOver_isGalois F Ω (p ^ n) χ
  letI : CharP L p := charP_of_injective_algebraMap' F p
  let f : Multiplicative (ZMod (p ^ n)) →*
      Multiplicative (primeFieldTruncatedWitt p n) :=
    (TruncatedWittVector.zmodEquivTrunc p n).toAddEquiv.toAddMonoidHom.toMultiplicative
  let χW : (L ≃ₐ[F] L) →*
      Multiplicative (primeFieldTruncatedWitt p n) :=
    f.comp (cyclicCharacterFiniteOver F Ω (p ^ n) χ)
  have hf : Function.Injective f := by
    intro a b h
    have heq : (TruncatedWittVector.zmodEquivTrunc p n)
        (Multiplicative.toAdd a) =
        (TruncatedWittVector.zmodEquivTrunc p n)
          (Multiplicative.toAdd b) :=
      congrArg Multiplicative.toAdd h
    exact congrArg Multiplicative.ofAdd
      ((TruncatedWittVector.zmodEquivTrunc p n).injective heq)
  have hχW : Function.Injective χW :=
    hf.comp (cyclicCharacterFiniteOver_injective F Ω (p ^ n) χ)
  obtain ⟨x, t, hAS, hdisp⟩ := prime_field_witt_character_yields_asw χW
  exact ⟨x, t, hAS, prime_field_witt_character_generator χW hχW t hdisp⟩

end AbsoluteArtinSchreierCharacter

section RootFieldComparison

variable {p n : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [CharP F p]

private theorem adjoin_le_of_witt_constant_difference
    (u v : TruncatedWittVector p n (AlgebraicClosure F))
    (h : ∃ c : primeFieldTruncatedWitt p n,
      u = v + primeFieldTruncatedWittMap p n (AlgebraicClosure F) c) :
    IntermediateField.adjoin F (Set.range fun i : Fin n => u.coeff i) ≤
      IntermediateField.adjoin F (Set.range fun i : Fin n => v.coeff i) := by
  obtain ⟨c, hc⟩ := h
  let M := IntermediateField.adjoin F (Set.range fun i : Fin n => v.coeff i)
  let vM : TruncatedWittVector p n M :=
    TruncatedWittVector.mk p fun i =>
      ⟨v.coeff i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hvM : truncatedWittMap M.subtype vM = v := by
    ext i
    rw [truncatedWittMap_coeff]
    rfl
  have hfac : M.subtype.comp (ZMod.castHom (dvd_refl p) M) =
      ZMod.castHom (dvd_refl p) (AlgebraicClosure F) :=
    RingHom.ext_zmod _ _
  have hcM : truncatedWittMap M.subtype
      (primeFieldTruncatedWittMap p n M c) =
        primeFieldTruncatedWittMap p n (AlgebraicClosure F) c := by
    ext i
    simpa only [truncatedWittMap_coeff, primeFieldTruncatedWittMap]
      using RingHom.congr_fun hfac (c.coeff i)
  have huM : truncatedWittMap M.subtype
      (vM + primeFieldTruncatedWittMap p n M c) = u := by
    rw [map_add, hvM, hcM, hc]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨i, rfl⟩
  have hi := congrArg (TruncatedWittVector.coeff i) huM
  rw [truncatedWittMap_coeff] at hi
  change u.coeff i ∈ M
  rw [← hi]
  exact (vM + primeFieldTruncatedWittMap p n M c).coeff i |>.property

theorem asw_root_field_eq_adjoin_of_root
    (x : TruncatedWittVector p n F)
    (η : TruncatedWittVector p n (AlgebraicClosure F))
    (hη : truncatedArtinSchreierWitt p n (AlgebraicClosure F) η =
      truncatedWittMap (algebraMap F (AlgebraicClosure F)) x) :
    artinSchreierWittRootField p F n x =
      IntermediateField.adjoin F (Set.range fun i : Fin n => η.coeff i) := by
  let ξ := artinSchreierWittRootInAlgebraicClosure p F n x
  have hker : truncatedArtinSchreierWitt p n (AlgebraicClosure F) (η - ξ) = 0 := by
    rw [map_sub, hη, artinSchreierWittRootInAlgebraicClosure_eq, sub_self]
  obtain ⟨c, hc⟩ :=
    ((Set.ext_iff.mp
      (primeFieldTruncatedWittMap_range_eq_ker p n (AlgebraicClosure F)))
      (η - ξ)).mpr hker
  have hηξ : η = ξ + primeFieldTruncatedWittMap p n (AlgebraicClosure F) c := by
    rw [hc]
    abel
  have hξη : ξ = η + primeFieldTruncatedWittMap p n (AlgebraicClosure F) (-c) := by
    rw [hηξ, map_neg]
    abel
  apply le_antisymm
  · exact adjoin_le_of_witt_constant_difference ξ η ⟨-c, hξη⟩
  · exact adjoin_le_of_witt_constant_difference η ξ ⟨c, hηξ⟩

end RootFieldComparison

section AbsoluteRootFieldComparison

variable {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [CharP F p]

theorem absolute_cyclic_p_power_character_has_root_field
    (n : ℕ) (χ : H1CyclicCharactersOver F (SeparableClosure F) (p ^ n)) :
    ∃ x : TruncatedWittVector p n F,
      artinSchreierWittRootField p F n x =
        ((separableClosure F (AlgebraicClosure F)).val.comp
          (cyclicCharacterFieldOver F (SeparableClosure F) (p ^ n) χ).val).fieldRange := by
  let E := cyclicCharacterFieldOver F (SeparableClosure F) (p ^ n) χ
  letI : CharP E p := charP_of_injective_algebraMap' F p
  let i : E →ₐ[F] AlgebraicClosure F :=
    (separableClosure F (AlgebraicClosure F)).val.comp E.val
  obtain ⟨x, t, ht, hgen⟩ :=
    absolute_cyclic_p_power_character_has_asw_generator
      (p := p) (F := F) (Ω := SeparableClosure F) n χ
  let η : TruncatedWittVector p n (AlgebraicClosure F) :=
    truncatedWittMap i.toRingHom t
  have hη : truncatedArtinSchreierWitt p n (AlgebraicClosure F) η =
      truncatedWittMap (algebraMap F (AlgebraicClosure F)) x := by
    rw [← truncatedWittMap_artinSchreierWitt, ht]
    rw [truncatedWittMap_comp]
    have hbase : i.toRingHom.comp (algebraMap F E) =
        algebraMap F (AlgebraicClosure F) := by
      ext a
      exact i.commutes a
    rw [hbase]
  refine ⟨x, ?_⟩
  rw [asw_root_field_eq_adjoin_of_root x η hη]
  have hmap : IntermediateField.adjoin F
      (Set.range fun k : Fin n => η.coeff k) =
      (IntermediateField.adjoin F
        (Set.range fun k : Fin n => t.coeff k)).map i := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    simp only [η, truncatedWittMap_coeff]
    rfl
  rw [hmap, hgen, ← AlgHom.fieldRange_eq_map]

end AbsoluteRootFieldComparison

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem root_norm_iff_symbol_zero (n : ℕ)
    (x : TruncatedWittVector p n K) (a : Kˣ) :
    IsArtinSchreierWittRootNorm p K n x a ↔
      wittNormResidueSymbol p K n x a = 0 := by
  letI := artinSchreierWittRootField_finiteDimensional p K n x
  have hk := ClassFormation.concreteAbelianArtinHom_ker K
    (artinSchreierWittRootField p K n x)
    (artinSchreierWittRootEmbedding p K n x)
    (LocalClassFieldTheory.localResidueDatum K)
    (LocalClassFieldTheory.concreteLocalHenselianValuation K)
    (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
  have hzero : artinSchreierWittCharacter p K n x 1 = 0 :=
    congrArg Multiplicative.toAdd
      ((artinSchreierWittCharacterHom p K n x).map_one)
  change a ∈ ClassFieldTheory.fieldNormSubgroup K
      (artinSchreierWittRootField p K n x) ↔ _
  rw [← hk, MonoidHom.mem_ker]
  constructor
  · intro h
    change wittLocalArtinHom p K n x a = 1 at h
    simpa [wittNormResidueSymbol, h] using hzero
  · intro h
    apply artinSchreierWittCharacter_injective p K n x
    simpa [wittNormResidueSymbol, hzero] using h

theorem norm_intersection_iff_common_kernel (n : ℕ) (a : Kˣ) :
    (∀ x : TruncatedWittVector p n K,
      IsArtinSchreierWittRootNorm p K n x a) ↔
    (∀ x : TruncatedWittVector p n K,
      wittNormResidueSymbol p K n x a = 0) := by
  exact forall_congr' fun x => root_norm_iff_symbol_zero n x a

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The zero-length edge of the actual root-norm intersection. -/
theorem norm_intersection_zero (a : Kˣ)
    (_ha : ∀ x : TruncatedWittVector p 0 K,
      IsArtinSchreierWittRootNorm p K 0 x a) :
    IsPpowUnit K p 0 a := by
  exact ⟨a, by simp⟩

#print axioms NT0349ActualASWNormIntersection.root_norm_iff_symbol_zero
#print axioms NT0349ActualASWNormIntersection.norm_intersection_iff_common_kernel
#print axioms NT0349ActualASWNormIntersection.norm_intersection_zero
#print axioms NT0349ActualASWNormIntersection.additive_character_is_displacement
#print axioms NT0349ActualASWNormIntersection.additive_character_yields_artin_schreier
#print axioms NT0349ActualASWNormIntersection.prime_field_character_yields_artin_schreier
#print axioms NT0349ActualASWNormIntersection.prime_field_character_generator
#print axioms NT0349ActualASWNormIntersection.absolute_prime_character_has_artin_schreier_generator
#print axioms NT0349ActualASWNormIntersection.absolute_prime_character_generated_by_artin_schreier_root
#print axioms NT0349ActualASWNormIntersection.additive_cocycle_is_displacement
#print axioms NT0349ActualASWNormIntersection.witt_cocycle_is_displacement
#print axioms NT0349ActualASWNormIntersection.prime_field_witt_character_yields_asw
#print axioms NT0349ActualASWNormIntersection.prime_field_witt_character_generator
#print axioms NT0349ActualASWNormIntersection.absolute_cyclic_p_power_character_has_asw_generator
#print axioms NT0349ActualASWNormIntersection.asw_root_field_eq_adjoin_of_root
#print axioms NT0349ActualASWNormIntersection.absolute_cyclic_p_power_character_has_root_field

end
end NT0349ActualASWNormIntersection


end NT0349Inline_NT0349ActualASWNormIntersection


/-! ===== inlined from `NT0349PropertyTwo.lean` ===== -/

section NT0349Inline_NT0349PropertyTwo

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (n : ℕ)

/-- Clause (ii): the Witt norm-residue symbol is additive in the
Witt-vector argument. -/
theorem property_two (x y : TruncatedWittVector p n K) (a : Kˣ) :
    wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a + wittNormResidueSymbol p K n y a := by
  haveI := artinSchreierWittRootField_finiteDimensional p K n x
  haveI := artinSchreierWittRootField_finiteDimensional p K n y
  haveI := artinSchreierWittRootField_finiteDimensional p K n (x + y)
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n x) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n y) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K (artinSchreierWittRootField p K n (x + y)) :=
    { is_comm := inferInstance }
  haveI : IsAbelianGalois K ((artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K))) :=
    NT0349Partial.additive_common_root_field_isAbelianGalois n x y
  haveI : FiniteDimensional K ((artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K))) := inferInstance
  have hMsep : (artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)) ≤ separableClosure K (AlgebraicClosure K) :=
    sup_le (le_separableClosure K (AlgebraicClosure K) _)
      (le_separableClosure K (AlgebraicClosure K) _)
  let iM : ↥(artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)) →ₐ[K] SeparableClosure K :=
    IntermediateField.inclusion hMsep
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
    (E := AlgebraicClosure K)
    (K₁ := ↥(artinSchreierWittRootField p K n x ⊔
      artinSchreierWittRootField p K n y : IntermediateField K
        (AlgebraicClosure K)))
      (concreteLocalAbelianArtinHom K ↥(artinSchreierWittRootField
        p K n x ⊔ artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) iM a)
  -- restriction of the compositum Artin automorphism to each root field
  have key : ∀ (E : IntermediateField K (AlgebraicClosure K))
      (hEM : E ≤ (artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)))
      [FiniteDimensional K ↥E] [IsGalois K ↥E]
      [IsMulCommutative (↥E ≃ₐ[K] ↥E)],
      AlgEquiv.restrictNormalHom ↥E σ =
        concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IntermediateField.inclusion hEM)) a := by
    intro E hEM hFd hGal hComm
    letI : IsAbelianGalois K ↥E := { is_comm := inferInstance }
    letI : Algebra ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) :=
      (IntermediateField.inclusion hEM).toRingHom.toAlgebra
    letI : IsScalarTower K ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) :=
      IsScalarTower.of_algebraMap_eq fun r => rfl
    letI : IsScalarTower ↥E ↥(artinSchreierWittRootField p K n x ⊔
        artinSchreierWittRootField p K n y : IntermediateField K
          (AlgebraicClosure K)) (AlgebraicClosure K) :=
      IsScalarTower.of_algebraMap_eq fun w => rfl
    have htalg : IsScalarTower.toAlgHom K ↥E
        ↥(artinSchreierWittRootField p K n x ⊔
          artinSchreierWittRootField p K n y : IntermediateField K
            (AlgebraicClosure K)) =
        IntermediateField.inclusion hEM := AlgHom.ext fun _ => rfl
    calc AlgEquiv.restrictNormalHom ↥E σ
        = AlgEquiv.restrictNormalHom ↥E
            (AlgEquiv.restrictNormalHom ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) σ) :=
          IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply ↥E
            ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) σ
      _ = AlgEquiv.restrictNormalHom ↥E
            (concreteLocalAbelianArtinHom K ↥(artinSchreierWittRootField
              p K n x ⊔ artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)) iM a) := by rw [hσ]
      _ = concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IsScalarTower.toAlgHom K ↥E
            ↥(artinSchreierWittRootField p K n x ⊔
              artinSchreierWittRootField p K n y : IntermediateField K
                (AlgebraicClosure K)))) a := by
          have h := congrArg (fun φ : Kˣ →* Gal(↥E/K) => φ a)
            (concreteLocalAbelianArtinHom_restrict_tower K ↥E
              ↥(artinSchreierWittRootField p K n x ⊔
                artinSchreierWittRootField p K n y : IntermediateField K
                  (AlgebraicClosure K)) iM)
          simpa using h
      _ = concreteLocalAbelianArtinHom K ↥E
          (iM.comp (IntermediateField.inclusion hEM)) a := by rw [htalg]
  -- identify the restrictions with the ASW local Artin maps
  have keyX : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n x) σ =
      wittLocalArtinHom p K n x a := by
    have h1 := key (artinSchreierWittRootField p K n x) le_sup_left
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n x)
      (iM.comp (IntermediateField.inclusion le_sup_left))
      (artinSchreierWittRootEmbedding p K n x)] at h1
    exact h1
  have keyY : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n y) σ =
      wittLocalArtinHom p K n y a := by
    have h1 := key (artinSchreierWittRootField p K n y) le_sup_right
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n y)
      (iM.comp (IntermediateField.inclusion le_sup_right))
      (artinSchreierWittRootEmbedding p K n y)] at h1
    exact h1
  have keyXY : AlgEquiv.restrictNormalHom
      ↥(artinSchreierWittRootField p K n (x + y)) σ =
      wittLocalArtinHom p K n (x + y) a := by
    have h1 := key (artinSchreierWittRootField p K n (x + y))
      (NT0349Partial.additive_root_field_le n x y)
    rw [concreteLocalAbelianArtinHom_embedding_independent K
      ↥(artinSchreierWittRootField p K n (x + y))
      (iM.comp (IntermediateField.inclusion
        (NT0349Partial.additive_root_field_le n x y)))
      (artinSchreierWittRootEmbedding p K n (x + y))] at h1
    exact h1
  -- assemble
  change artinSchreierWittCharacter p K n (x + y)
      (wittLocalArtinHom p K n (x + y) a) =
    artinSchreierWittCharacter p K n x (wittLocalArtinHom p K n x a) +
      artinSchreierWittCharacter p K n y (wittLocalArtinHom p K n y a)
  rw [← keyX, ← keyY, ← keyXY]
  exact NT0349Partial.ambient_character_add n x y σ

end
end NT0349Scratch

#print axioms NT0349Scratch.property_two


end NT0349Inline_NT0349PropertyTwo


/-! ===== inlined from `NT0349PropertySixForward.lean` ===== -/

section NT0349Inline_NT0349PropertySixForward

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

/-- Evaluation of the descended finite character on a restriction from the
ambient separable closure agrees with the original absolute character. -/
theorem cyclicCharacterFiniteOver_apply_restrictNormalHom
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] {n : ℕ}
    (χ : H1CyclicCharactersOver K Ω n)
    [IsGalois K (cyclicCharacterFieldOver K Ω n χ)] (τ : Ω ≃ₐ[K] Ω) :
    cyclicCharacterFiniteOver K Ω n χ
      (AlgEquiv.restrictNormalHom (cyclicCharacterFieldOver K Ω n χ) τ) = χ τ := by
  have hc : IsClosed (χ.toMonoidHom.ker : Set (Ω ≃ₐ[K] Ω)) := by
    change IsClosed (χ ⁻¹' {1})
    exact IsClosed.preimage χ.continuous isClosed_singleton
  have he : ∀ σ : Ω ≃ₐ[K] Ω,
      (InfiniteGalois.normalAutEquivQuotient ⟨χ.toMonoidHom.ker, hc⟩).symm
        ((AlgEquiv.restrictNormalHom (cyclicCharacterFieldOver K Ω n χ) σ :
          ↥(cyclicCharacterFieldOver K Ω n χ) ≃ₐ[K]
            ↥(cyclicCharacterFieldOver K Ω n χ))) =
        QuotientGroup.mk' χ.toMonoidHom.ker σ := by
    intro σ
    have h := InfiniteGalois.normalAutEquivQuotient_apply ⟨χ.toMonoidHom.ker, hc⟩ σ
    rw [MulEquiv.symm_apply_eq]
    exact h.symm
  have hdef : cyclicCharacterFiniteOver K Ω n χ =
      χ.toMonoidHom.range.subtype.comp
        ((QuotientGroup.quotientKerEquivRange χ.toMonoidHom).toMonoidHom.comp
          (InfiniteGalois.normalAutEquivQuotient
            ⟨χ.toMonoidHom.ker, hc⟩).symm.toMonoidHom) := rfl
  rw [hdef]
  show χ.toMonoidHom.range.subtype
      ((QuotientGroup.quotientKerEquivRange χ.toMonoidHom)
        ((InfiniteGalois.normalAutEquivQuotient ⟨χ.toMonoidHom.ker, hc⟩).symm
          ((AlgEquiv.restrictNormalHom (cyclicCharacterFieldOver K Ω n χ) τ :
            ↥(cyclicCharacterFieldOver K Ω n χ) ≃ₐ[K]
              ↥(cyclicCharacterFieldOver K Ω n χ))))) =
    χ τ
  rw [he τ]
  rfl

/-- **The remaining input**: the char-p local existence theorem — every open
finite-index subgroup of `Kˣ` contains the norm subgroup of a finite abelian
extension realized inside the separable closure.  This is the only missing
piece of clause (vi); see the status file for the porting state of the
recovered Lubin–Tate reference chain. -/
def LocalExistenceInput (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Prop :=
  ∀ (H : Subgroup Kˣ) [H.FiniteIndex], IsOpen (H : Set Kˣ) →
    ∃ (L : IntermediateField K (SeparableClosure K))
      (hfin : FiniteDimensional K ↥L) (_hab : IsAbelianGalois K ↥L),
      @ClassFieldTheory.fieldNormSubgroup K ↥L _ _ _ hfin ≤ H

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Clause (vi) forward, contrapositive form: a non-`p^n`-power is detected by
some Witt norm-residue symbol. -/
theorem exists_root_symbol_nonzero_of_nonpower
    (hexist : LocalExistenceInput K) (n : ℕ) (a : Kˣ)
    (ha : ¬ IsPpowUnit K p n a) :
    ∃ x : TruncatedWittVector p n K, wittNormResidueSymbol p K n x a ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨χ, hχ⟩ :=
    NT0349PowerSeparation.exists_continuous_character_separating_nonpower
      K (p ^ n) a ha
  let H : Subgroup Kˣ := χ.toMonoidHom.ker
  haveI : H.FiniteIndex := Subgroup.finiteIndex_ker χ.toMonoidHom
  have hopen : IsOpen (H : Set Kˣ) := by
    change IsOpen (χ ⁻¹' {1})
    exact (isOpen_discrete {1}).preimage χ.continuous
  obtain ⟨L, hLfin, hLab, hnorm⟩ := hexist H hopen
  haveI : FiniteDimensional K ↥L := hLfin
  haveI : IsAbelianGalois K ↥L := hLab
  obtain ⟨ψ, hψcomp, hψa⟩ :=
    NT0349ActualCharacterRealization.actual_artin_character_detects K ↥L
      L.val (p ^ n) χ a hχ (by exact hnorm)
  -- the absolute Galois character induced by ψ
  have hkerL : L.fixingSubgroup ≤
      (ψ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) ↥L)).ker := by
    rw [← L.restrictNormalHom_ker]
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]
  have hkeropen : IsOpen ((ψ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) ↥L)).ker :
      Set (SeparableClosure K ≃ₐ[K] SeparableClosure K)) :=
    Subgroup.isOpen_mono hkerL (IntermediateField.fixingSubgroup_isOpen L)
  let χabs : H1CyclicCharactersOver K (SeparableClosure K) (p ^ n) :=
    { toMonoidHom := ψ.comp (AlgEquiv.restrictNormalHom ↥L)
      continuous_toFun := by
        apply continuous_of_continuousAt_one (ψ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) ↥L))
        change Filter.Tendsto (ψ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) ↥L))
          (nhds 1) (nhds _)
        rw [map_one, nhds_discrete (Multiplicative (ZMod (p ^ n))),
          Filter.tendsto_pure]
        exact hkeropen.mem_nhds (Subgroup.one_mem _) }
  -- the character field sits inside L
  have hCL : cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs ≤ L := by
    have h1 : L.fixingSubgroup ≤ χabs.toMonoidHom.ker := hkerL
    calc cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs
        = IntermediateField.fixedField χabs.toMonoidHom.ker := rfl
      _ ≤ IntermediateField.fixedField L.fixingSubgroup :=
          IntermediateField.fixedField_le h1
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  -- the character field's Galois data
  haveI : FiniteDimensional K ↥(cyclicCharacterFieldOver K (SeparableClosure K)
      (p ^ n) χabs) :=
    cyclicCharacterFieldOver_finite K (SeparableClosure K) (p ^ n) χabs
  haveI : IsGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K)
      (p ^ n) χabs) :=
    cyclicCharacterFieldOver_isGalois K (SeparableClosure K) (p ^ n) χabs
  haveI : IsMulCommutative (↥(cyclicCharacterFieldOver K (SeparableClosure K)
      (p ^ n) χabs) ≃ₐ[K] ↥(cyclicCharacterFieldOver K (SeparableClosure K)
        (p ^ n) χabs)) :=
    ⟨⟨fun σ τ => by
        apply cyclicCharacterFiniteOver_injective K (SeparableClosure K)
          (p ^ n) χabs
        rw [map_mul, map_mul, mul_comm]⟩⟩
  haveI : IsAbelianGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K)
      (p ^ n) χabs) := { is_comm := inferInstance }
  -- the ASW root field realizing the character field
  obtain ⟨x, hx⟩ :=
    NT0349ActualASWNormIntersection.absolute_cyclic_p_power_character_has_root_field
      (p := p) (F := K) n χabs
  haveI := artinSchreierWittRootField_finiteDimensional p K n x
  refine ⟨x, fun hsym0 => ?_⟩
  have hnormEx : IsArtinSchreierWittRootNorm p K n x a :=
    (NT0349ActualASWNormIntersection.root_norm_iff_symbol_zero n x a).mpr hsym0
  change a ∈ ClassFieldTheory.fieldNormSubgroup K
    ↥(artinSchreierWittRootField p K n x) at hnormEx
  -- the isomorphism between the character field and the root field
  let j : ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) →ₐ[K]
      AlgebraicClosure K :=
    (separableClosure K (AlgebraicClosure K)).val.comp
      (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
  let f : ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) →ₐ[K]
      ↥(artinSchreierWittRootField p K n x) :=
    { toFun := fun c => ⟨j c, by
        rw [hx]
        exact AlgHom.mem_fieldRange.mpr ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun _ _ => Subtype.ext (map_mul j _ _)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun _ _ => Subtype.ext (map_add j _ _)
      commutes' := fun r => Subtype.ext (j.commutes r) }
  let e : ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ≃ₐ[K]
      ↥(artinSchreierWittRootField p K n x) := AlgEquiv.ofBijective f ⟨by
        intro c₁ c₂ h
        have h2 : (f c₁).val = (f c₂).val := congrArg Subtype.val h
        exact j.toRingHom.injective h2, by
        intro y
        have hy : (y : AlgebraicClosure K) ∈ j.fieldRange := by
          rw [← hx]
          exact y.2
        obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.mp hy
        exact ⟨c, Subtype.ext hc⟩⟩
  -- transport the norm membership to the character field
  have hnormC : a ∈ ClassFieldTheory.fieldNormSubgroup K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) := by
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp hnormEx
    refine MonoidHom.mem_range.mpr
      ⟨Units.map (e.symm.toRingEquiv : ↥(artinSchreierWittRootField p K n x) ≃*
          ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)).toMonoidHom w, ?_⟩
    apply Units.ext
    have hval : ∀ {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M]
        (v : Mˣ), (ClassFieldTheory.fieldNormHom K M v : K) =
        Algebra.norm K (v : M) := fun _ => rfl
    rw [hval]
    show Algebra.norm K (e.symm (w : ↥(artinSchreierWittRootField p K n x))) =
      (a : K)
    rw [Algebra.norm_eq_of_algEquiv]
    have hw' : (ClassFieldTheory.fieldNormHom K
        ↥(artinSchreierWittRootField p K n x) w : K) = (a : K) :=
      congrArg Units.val hw
    rw [hval] at hw'
    exact hw'
  -- the Artin symbol of a on the character field is trivial
  have hartin : concreteLocalAbelianArtinHom K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
      (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
      a = 1 := by
    have hk : a ∈ (ClassFormation.concreteAbelianArtinHom K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
        (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
        (LocalClassFieldTheory.localResidueDatum K)
        (LocalClassFieldTheory.concreteLocalHenselianValuation K)
        (LocalClassFieldTheory.concreteAbsoluteUnits_satisfiesClassFieldAxiom K)).ker := by
      rw [ClassFormation.concreteAbelianArtinHom_ker]
      exact hnormC
    exact MonoidHom.mem_ker.mp hk
  -- tower restriction: the Artin symbol of a on the character field is the
  -- restriction of its Artin symbol on L
  letI : Algebra ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
      ↥L := (IntermediateField.inclusion hCL).toRingHom.toAlgebra
  letI : IsScalarTower K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  letI : IsScalarTower
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L
      (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun w => rfl
  have hemb : L.val.comp (IsScalarTower.toAlgHom K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L) =
      (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val := by
    rw [show IsScalarTower.toAlgHom K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L =
        IntermediateField.inclusion hCL from AlgHom.ext fun _ => rfl]
    exact AlgHom.ext fun _ => rfl
  have htower : AlgEquiv.restrictNormalHom
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
      (concreteLocalAbelianArtinHom K ↥L L.val a) =
      concreteLocalAbelianArtinHom K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
        (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
        a := by
    have h := congrArg (fun φ : Kˣ →* Gal(↥(cyclicCharacterFieldOver K
        (SeparableClosure K) (p ^ n) χabs)/K) => φ a)
      (concreteLocalAbelianArtinHom_restrict_tower K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L
        L.val)
    rw [hemb] at h
    simpa using h
  -- lift the Artin symbol on L to the absolute Galois group
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
    (E := SeparableClosure K) (K₁ := ↥L)
    (concreteLocalAbelianArtinHom K ↥L L.val a)
  -- compute the descended character on the character-field Artin symbol
  have hcomp : cyclicCharacterFiniteOver K (SeparableClosure K) (p ^ n) χabs
        (concreteLocalAbelianArtinHom K
          ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
          (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
          a) =
        ψ (concreteLocalAbelianArtinHom K ↥L L.val a) := by
    calc cyclicCharacterFiniteOver K (SeparableClosure K) (p ^ n) χabs
          (concreteLocalAbelianArtinHom K
            ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
            (cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs).val
            a)
        = cyclicCharacterFiniteOver K (SeparableClosure K) (p ^ n) χabs
            (AlgEquiv.restrictNormalHom
              ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
              (concreteLocalAbelianArtinHom K ↥L L.val a)) := by
          rw [htower]
      _ = cyclicCharacterFiniteOver K (SeparableClosure K) (p ^ n) χabs
            (AlgEquiv.restrictNormalHom
              ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
              (AlgEquiv.restrictNormalHom ↥L τ)) := by
          rw [← hτ]
      _ = cyclicCharacterFiniteOver K (SeparableClosure K) (p ^ n) χabs
            (AlgEquiv.restrictNormalHom
              ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs)
              τ) := by
          rw [← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply
            ↥(cyclicCharacterFieldOver K (SeparableClosure K) (p ^ n) χabs) ↥L τ]
      _ = χabs τ := cyclicCharacterFiniteOver_apply_restrictNormalHom χabs τ
      _ = ψ (AlgEquiv.restrictNormalHom ↥L τ) := rfl
      _ = ψ (concreteLocalAbelianArtinHom K ↥L L.val a) := by rw [hτ]
  -- contradiction
  have hfin : ψ (concreteLocalAbelianArtinHom K ↥L L.val a) = 1 := by
    rw [← hcomp, hartin, map_one]
  exact hψa hfin

/-- Clause (vi) forward direction, conditional on the local existence
input. -/
theorem property_six_forward
    (hexist : LocalExistenceInput K) (n : ℕ) (a : Kˣ)
    (h : ∀ x : TruncatedWittVector p n K, wittNormResidueSymbol p K n x a = 0) :
    IsPpowUnit K p n a := by
  by_contra ha
  obtain ⟨x, hx⟩ := exists_root_symbol_nonzero_of_nonpower hexist n a ha
  exact hx (h x)

/-- The norm-intersection form of clause (vi) forward, conditional on the
local existence input. -/
theorem norm_intersection_subset_ppow
    (hexist : LocalExistenceInput K) (n : ℕ) (a : Kˣ)
    (h : ∀ x : TruncatedWittVector p n K,
      IsArtinSchreierWittRootNorm p K n x a) :
    IsPpowUnit K p n a :=
  property_six_forward hexist n a fun x =>
    (NT0349ActualASWNormIntersection.root_norm_iff_symbol_zero n x a).mp (h x)

end
end NT0349Scratch

#print axioms NT0349Scratch.cyclicCharacterFiniteOver_apply_restrictNormalHom
#print axioms NT0349Scratch.exists_root_symbol_nonzero_of_nonpower
#print axioms NT0349Scratch.property_six_forward
#print axioms NT0349Scratch.norm_intersection_subset_ppow


end NT0349Inline_NT0349PropertySixForward


/-! ===== inlined from `NT0349ExistenceFactors.lean` ===== -/

section NT0349Inline_NT0349ExistenceFactors

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

/-- Norm subgroups are antitone in the extension: norms from the larger
extension land in the norm subgroup of the smaller one (tower law). -/
theorem fieldNormSubgroup_antitone
    {K : Type} [Field K]
    {E F : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K ↥E] [FiniteDimensional K ↥F] (hEF : E ≤ F) :
    ClassFieldTheory.fieldNormSubgroup K ↥F ≤
      ClassFieldTheory.fieldNormSubgroup K ↥E := by
  letI : Algebra ↥E ↥F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K ↥E ↥F := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : FiniteDimensional ↥E ↥F := FiniteDimensional.right K ↥E ↥F
  intro a ha
  obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp ha
  refine MonoidHom.mem_range.mpr ⟨Units.map (Algebra.norm ↥E) z, ?_⟩
  apply Units.ext
  show Algebra.norm K (Algebra.norm ↥E (z : ↥F)) = Algebra.norm K (z : ↥F)
  exact Algebra.norm_norm

/-- A compositum of two abelian Galois intermediate fields of an ambient
Galois extension is abelian Galois (generic ambient version of
`NT0349Partial.abelianGalois_sup`). -/
theorem abelianGalois_sup_of_isGalois
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (E F : IntermediateField K Ω)
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    IsAbelianGalois K ↑(E ⊔ F : IntermediateField K Ω) := by
  let M : IntermediateField K Ω := E ⊔ F
  haveI : IsGalois K M := inferInstance
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  obtain ⟨σ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := M) (E := Ω) σ
  obtain ⟨τ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := M) (E := Ω) τ
  let δ : Ω ≃ₐ[K] Ω := (σ' * τ') / (τ' * σ')
  have hE : δ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom E) σ')
        ((AlgEquiv.restrictNormalHom E) τ')]
    exact div_self' _
  have hF : δ ∈ F.fixingSubgroup := by
    rw [← F.restrictNormalHom_ker, MonoidHom.mem_ker]
    dsimp [δ]
    rw [map_div, map_mul, map_mul,
      mul_comm ((AlgEquiv.restrictNormalHom F) σ')
        ((AlgEquiv.restrictNormalHom F) τ')]
    exact div_self' _
  have hM : δ ∈ M.fixingSubgroup := by
    rw [show M.fixingSubgroup = E.fixingSubgroup ⊓ F.fixingSubgroup from
      IntermediateField.fixingSubgroup_sup]
    exact ⟨hE, hF⟩
  have hδ : (AlgEquiv.restrictNormalHom M) δ = 1 := by
    rw [← M.restrictNormalHom_ker] at hM
    exact MonoidHom.mem_ker.mp hM
  dsimp [δ] at hδ
  rw [map_div, map_mul, map_mul, div_eq_one] at hδ
  exact hδ

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Unramified factor** of the local existence theorem: for every positive
`d` there is a finite abelian extension whose norm subgroup consists of
elements of valuation divisible by `d`.  (Porting gap: reference
`Existence/FiniteUnramifiedField.lean` + `UnramifiedNormContainment.lean`.) -/
def UnramifiedFactorInput (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Prop :=
  ∀ (d : ℕ), 0 < d →
    ∃ (U : IntermediateField K (SeparableClosure K))
      (hfin : FiniteDimensional K ↥U) (_hab : IsAbelianGalois K ↥U),
      @ClassFieldTheory.fieldNormSubgroup K ↥U _ _ _ hfin ≤
        NT0349PowerSeparation.valuationDivisibleSubgroup K d

/-- **Ramified (Lubin–Tate) factor** of the local existence theorem: for every
uniformizer `ϖ` and positive level `m` there is a finite abelian extension
whose norm subgroup is contained in `⟨ϖ⟩ × U^(m)`.  (Porting gap: reference
`Existence/EqualCharacteristic.lean`, the completed-theta chain.) -/
def RamifiedFactorInput (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Prop :=
  ∀ (ϖ : Kˣ),
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1 →
    ∀ (m : ℕ), 0 < m →
      ∃ (T : IntermediateField K (SeparableClosure K))
        (hfin : FiniteDimensional K ↥T) (_hab : IsAbelianGalois K ↥T),
        @ClassFieldTheory.fieldNormSubgroup K ↥T _ _ _ hfin ≤
          NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m

/-- The local existence theorem follows from its unramified and ramified
(Lubin–Tate) factors, via the compositum and the standard-subgroup
intersection computation. -/
theorem localExistenceInput_of_factors
    (hunr : UnramifiedFactorInput K) (hram : RamifiedFactorInput K) :
    LocalExistenceInput K := by
  intro H hfin hopen
  obtain ⟨ϖ, d, n, hϖ, hd, hstd⟩ :=
    NT0349PowerSeparation.exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex
      K H hopen
  obtain ⟨U, hUfin, hUab, hUle⟩ := hunr d hd
  obtain ⟨T, hTfin, hTab, hTle⟩ := hram ϖ hϖ (n + 1) (Nat.zero_lt_succ n)
  haveI : FiniteDimensional K ↥U := hUfin
  haveI : IsAbelianGalois K ↥U := hUab
  haveI : FiniteDimensional K ↥T := hTfin
  haveI : IsAbelianGalois K ↥T := hTab
  refine ⟨U ⊔ T, inferInstance, abelianGalois_sup_of_isGalois U T, ?_⟩
  have hTle' : ClassFieldTheory.fieldNormSubgroup K ↥T ≤
      NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 n := by
    apply le_trans hTle
    apply sup_le_sup le_rfl
    exact Subgroup.map_mono (LocalFieldTheory.principalUnits_antitone K
      (Nat.le_succ n))
  calc ClassFieldTheory.fieldNormSubgroup K ↥(U ⊔ T)
      ≤ ClassFieldTheory.fieldNormSubgroup K ↥U ⊓
        ClassFieldTheory.fieldNormSubgroup K ↥T :=
        le_inf (fieldNormSubgroup_antitone le_sup_left)
          (fieldNormSubgroup_antitone le_sup_right)
    _ ≤ NT0349PowerSeparation.valuationDivisibleSubgroup K d ⊓
        NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 n :=
        inf_le_inf hUle hTle'
    _ ≤ NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ d n :=
        NT0349PowerSeparation.valuationDivisible_inf_uniformizerPrincipal_le
          K ϖ d n hϖ
    _ ≤ H := hstd

end
end NT0349Scratch

#print axioms NT0349Scratch.localExistenceInput_of_factors


end NT0349Inline_NT0349ExistenceFactors


/-! ===== inlined from `NT0349UnramifiedNormContainment.lean` ===== -/

section NT0349Inline_NT0349UnramifiedNormContainment
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Original proof adapted from ClassFieldTheory/AbstractClassFieldTheory/Reciprocity/ValuationContinuity.lean.
-/

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace ClassFormation
open ClassFormation CyclicCohomology KummerTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
namespace DegreeData

/-- Reduction modulo `f` after the normalized degree `d_K`. -/
def unramifiedDegreeHom (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    K.toSubgroup →ₜ* Multiplicative (ZMod f) :=
  (zHatReductionMul f hf).comp (D.normalizedDegree K)

/-- The subgroup of `G_K` fixing the degree-`f` unramified extension. -/
def unramifiedDegreeKernelWithin (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    Subgroup K.toSubgroup :=
  (unramifiedDegreeHom D K f hf).toMonoidHom.ker

/-- The defining kernel equation for the reduction subgroup. -/
theorem unramifiedDegreeKernelWithin_eq_ker (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    unramifiedDegreeKernelWithin D K f hf =
      (unramifiedDegreeHom D K f hf).toMonoidHom.ker := by
  rfl

/--
The kernel of normalized degree modulo a positive integer is closed inside the finite-residue
field subgroup.
-/
theorem unramifiedDegreeKernelWithin_isClosed (D : DegreeData G)
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    IsClosed (unramifiedDegreeKernelWithin D K f hf :
      Set K.toSubgroup) := by
  change IsClosed
    ((unramifiedDegreeHom D K f hf) ⁻¹' ({1} :
      Set (Multiplicative (ZMod f))))
  exact isClosed_singleton.preimage
    (unramifiedDegreeHom D K f hf).continuous_toFun

/-- The actual fixed field of the reduction-modulo-`f` kernel of `d_K`. -/
def unramifiedExtensionOfDegree (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) : ClosedSubgroup G where
  toSubgroup :=
    (unramifiedDegreeKernelWithin D K f hf).map K.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      (Subtype.val ''
        (unramifiedDegreeKernelWithin D K f hf : Set K.toSubgroup))
    exact K.field.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (unramifiedDegreeKernelWithin_isClosed D K f hf)

/--
Characterizes `g ∈ unramifiedExtensionOfDegree D K f hf` by the equivalent condition `∃ k :
K.toSubgroup, k ∈ unramifiedDegreeKernelWithin D K f hf ∧ k.1 = g`.
-/
@[simp]
theorem mem_unramifiedExtensionOfDegree_iff (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) (g : G) :
    g ∈ unramifiedExtensionOfDegree D K f hf ↔
      ∃ k : K.toSubgroup,
        k ∈ unramifiedDegreeKernelWithin D K f hf ∧ k.1 = g :=
  Iff.rfl

/-- Proves the bound `(unramifiedExtensionOfDegree D K f hf).toSubgroup ≤ K.toSubgroup`. -/
theorem unramifiedExtensionOfDegree_le (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (unramifiedExtensionOfDegree D K f hf).toSubgroup ≤
      K.toSubgroup := by
  rintro g ⟨k, _, rfl⟩
  exact k.2

/--
Establishes the identity `extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
(unramifiedExtensionOfDegree_le D K f hf) = unramifiedDegreeKernelWithin D K f hf`.
-/
theorem extensionSubgroup_unramifiedExtensionOfDegree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
        (unramifiedExtensionOfDegree_le D K f hf) =
      unramifiedDegreeKernelWithin D K f hf := by
  ext k
  constructor
  · intro hk
    obtain ⟨t, ht, hts⟩ := hk
    have htk : t = k := by
      apply Subtype.ext
      exact hts
    simpa [htk] using ht
  · intro hk
    exact ⟨k, hk, rfl⟩

/-- The specified map is surjective: `Function.Surjective (unramifiedDegreeHom D K f hf)`. -/
theorem unramifiedDegreeHom_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    Function.Surjective (unramifiedDegreeHom D K f hf) := by
  intro z
  obtain ⟨w, hw⟩ := zHatReduction_surjective f hf z.toAdd
  obtain ⟨k, hk⟩ :=
    D.normalizedDegree_surjective K (Multiplicative.ofAdd w)
  refine ⟨k, ?_⟩
  apply Multiplicative.ext
  change zHatReduction f hf (D.normalizedDegree K k).toAdd = z.toAdd
  rw [hk]
  exact hw

/--
The extension subgroup of the canonical unramified degree-`f` extension is normal.
-/
instance unramifiedExtensionOfDegree_normal (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
      (unramifiedExtensionOfDegree_le D K f hf)).Normal := by
  rw [extensionSubgroup_unramifiedExtensionOfDegree D K f hf]
  change (unramifiedDegreeHom D K f hf).toMonoidHom.ker.Normal
  infer_instance

/-- The reduction kernel packages an actual finite Galois extension of `K`. -/
def finiteUnramifiedExtension (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) : FiniteGaloisSubextension K.field where
  field := unramifiedExtensionOfDegree D K f hf
  below := unramifiedExtensionOfDegree_le D K f hf
  normal := inferInstance
  finite := by
    rw [extensionSubgroup_unramifiedExtensionOfDegree D K f hf]
    let : NeZero f := ⟨Nat.ne_of_gt hf⟩
    let : Finite (Multiplicative (ZMod f)) := by
      change Finite (ZMod f)
      infer_instance
    let q := (unramifiedDegreeHom D K f hf).toMonoidHom
    exact Finite.of_injective
      (QuotientGroup.quotientKerEquivOfSurjective q
        (unramifiedDegreeHom_surjective D K f hf))
      (QuotientGroup.quotientKerEquivOfSurjective q
        (unramifiedDegreeHom_surjective D K f hf)).injective

/-- The extension subgroup carried by the bundled finite unramified
extension is the reduction kernel used to construct it. -/
theorem extensionSubgroup_finiteUnramifiedExtension
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    extensionSubgroup K.field (D.finiteUnramifiedExtension K f hf).field
        (D.finiteUnramifiedExtension K f hf).below =
      unramifiedDegreeKernelWithin D K f hf := by
  simpa only [finiteUnramifiedExtension] using
    extensionSubgroup_unramifiedExtensionOfDegree D K f hf


/-- The unramified extension has a cyclic, hence abelian, Galois quotient. -/
@[reducible] def finiteUnramifiedExtension_quotient_commutative (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    letI : (extensionSubgroup K.field
      (D.finiteUnramifiedExtension K f hf).field
      (D.finiteUnramifiedExtension K f hf).below).Normal :=
        (D.finiteUnramifiedExtension K f hf).normal
    IsMulCommutative (K.toSubgroup ⧸
      extensionSubgroup K.field
        (D.finiteUnramifiedExtension K f hf).field
        (D.finiteUnramifiedExtension K f hf).below) := by
  letI : (extensionSubgroup K.field
    (D.finiteUnramifiedExtension K f hf).field
    (D.finiteUnramifiedExtension K f hf).below).Normal :=
      (D.finiteUnramifiedExtension K f hf).normal
  let q := (unramifiedDegreeHom D K f hf).toMonoidHom
  have hsub :
      extensionSubgroup K.field
          (D.finiteUnramifiedExtension K f hf).field
          (D.finiteUnramifiedExtension K f hf).below = q.ker := by
    rw [D.extensionSubgroup_finiteUnramifiedExtension K f hf,
      D.unramifiedDegreeKernelWithin_eq_ker K f hf]
  let e :
      (K.toSubgroup ⧸
          extensionSubgroup K.field
            (D.finiteUnramifiedExtension K f hf).field
            (D.finiteUnramifiedExtension K f hf).below) ≃*
        Multiplicative (ZMod f) :=
    (QuotientGroup.quotientMulEquivOfEq hsub).trans
      (QuotientGroup.quotientKerEquivOfSurjective q
        (unramifiedDegreeHom_surjective D K f hf))
  exact
    { is_comm.comm := fun x y => by
        apply e.injective
        rw [map_mul, map_mul, mul_comm] }

/-- The reduction kernel contains inertia, so its fixed field is unramified. -/
theorem unramifiedExtensionOfDegree_isUnramified (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (DegreeData.AbstractExtension.mk (unramifiedExtensionOfDegree D K f hf) K.field
      (unramifiedExtensionOfDegree_le D K f hf)).IsUnramified D := by
  rw [(DegreeData.AbstractExtension.mk
    (unramifiedExtensionOfDegree D K f hf) K.field
    (unramifiedExtensionOfDegree_le D K f hf)).isUnramified_iff_inertia_le D]
  rintro g ⟨hgK, hgI⟩
  let k : K.toSubgroup := ⟨g, hgK⟩
  have hkI : k ∈ D.fieldInertiaWithin K.field := hgI
  have hkDegree : D.normalizedDegree K k = 1 := by
    have hkKer : k ∈ (D.normalizedDegree K).toMonoidHom.ker := by
      rw [D.normalizedDegree_ker K]
      exact hkI
    exact hkKer
  have hkReduction :
      k ∈ unramifiedDegreeKernelWithin D K f hf := by
    change unramifiedDegreeHom D K f hf k = 1
    change zHatReductionMul f hf (D.normalizedDegree K k) = 1
    rw [hkDegree, map_one]
  exact ⟨k, hkReduction, rfl⟩

/-- The finite extension cut out by reduction modulo `f` has positive degree
`f`. -/
theorem finiteUnramifiedExtension_degree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (((finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.degree : ℕ)) = f := by
  let : NeZero f := ⟨hf.ne'⟩
  let : Fintype (ZMod f) := ZMod.fintype f
  let q := (unramifiedDegreeHom D K f hf).toMonoidHom
  rw [← (finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.extensionSubgroup_index_eq_degree]
  change (extensionSubgroup K.field
      (D.finiteUnramifiedExtension K f hf).field
      (D.finiteUnramifiedExtension K f hf).below).index = f
  rw [D.extensionSubgroup_finiteUnramifiedExtension K f hf]
  rw [D.unramifiedDegreeKernelWithin_eq_ker K f hf]
  rw [Subgroup.index_ker]
  rw [MonoidHom.range_eq_top_of_surjective q
    (unramifiedDegreeHom_surjective D K f hf)]
  calc
    Nat.card (↑(⊤ : Subgroup (Multiplicative (ZMod f)))) =
        Nat.card (Multiplicative (ZMod f)) :=
      Nat.card_congr
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, Subgroup.mem_top x⟩
          left_inv := fun x ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
    _ = Nat.card (ZMod f) :=
      Nat.card_congr
        { toFun := Multiplicative.toAdd
          invFun := Multiplicative.ofAdd
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    _ = f := Nat.card_zmod f

/-- Thus the positive relative residue degree is also `f`. -/
theorem finiteUnramifiedExtension_residueDegree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (((finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.residueDegree D : ℕ)) = f := by
  let E := (finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension
  have hE : E.IsUnramified D := by
    simpa [E, finiteUnramifiedExtension,
      FiniteGaloisSubextension.toFiniteAbstractExtension] using
      unramifiedExtensionOfDegree_isUnramified D K f hf
  rw [E.residueDegree_eq_degree_of_isUnramified D hE]
  exact finiteUnramifiedExtension_degree D K f hf

end DegreeData
end ClassFormation

namespace LocalClassFieldTheory
open scoped ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
private theorem valuationAt_coe_eq_of_closedSubgroup_eq
    {G : Type} [Group G] [TopologicalSpace G]
    {D : DegreeData G} {A : Rep ℤ G}
    (v : ValuationData D A)
    (H H' : FiniteAbstractField G)
    (hHH' : H.field = H'.field)
    (x : ambientFixedAddSubgroup A H.field)
    (x' : ambientFixedAddSubgroup A H'.field)
    (hxx' : x.1 = x'.1) :
    ((v.valuationAt H x : v.valueGroup) : ZHat) =
      ((v.valuationAt H' x' : v.valueGroup) : ZHat) := by
  have hH : H = H' := by
    cases H
    cases H'
    cases hHH'
    rfl
  subst H'
  have hx : x = x' := Subtype.ext hxx'
  subst x'
  rfl

/-- At the distinguished abstract base field, the normalized valuation is
the original henselian valuation. -/
private theorem valuationAt_baseField_coe
    {G : Type} [Group G] [TopologicalSpace G]
    {D : DegreeData G} {A : Rep ℤ G}
    (v : ValuationData D A)
    (x : ambientFixedAddSubgroup A (baseField G)) :
    ((v.valuationAt (FiniteAbstractField.base G) x : v.valueGroup) : ZHat) =
      v.toAddMonoidHom x := by
  have hdivided :=
    v.residueDegree_nsmul_dividedAt (FiniteAbstractField.base G) x
  simp at hdivided
  change v.dividedAt (FiniteAbstractField.base G) x = v.toAddMonoidHom x
  rw [hdivided]
  let : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) (baseField G) le_rfl) := by
    simpa [FiniteAbstractField.base] using (FiniteAbstractField.base G).finite
  change v.toAddMonoidHom
      (relativeNorm A (baseField G) (baseField G)
        (le_baseField (baseField G)) x) = v.toAddMonoidHom x
  have hle : le_baseField (baseField G) =
      (le_refl (baseField G).toSubgroup) :=
    Subsingleton.elim _ _
  rw [hle, relativeNorm_self]

private def unramifiedDivisibleSubgroup
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (d : ℕ) : AddSubgroup (Additive Kˣ) where
  carrier := {x | (d : ℤ) ∣ concreteValuationMap K x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simpa [map_add] using dvd_add ha hb
  neg_mem' := by
    intro a ha
    simpa [map_neg] using dvd_neg.mpr ha

/-- The norm subgroup of the canonical unramified extension of degree d,
transported from fixed coefficients to the ordinary multiplicative group, is
contained in the subgroup whose normalized valuation is divisible by d. -/
theorem finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    let D := localResidueDatum K
    let Kfinite : FiniteAbstractField (concreteAbsoluteGalois K) :=
      concreteFiniteAbstractBase K
    let Kresidue := Kfinite.toFiniteResidueAbstractField D
    let U := ClassFormation.DegreeData.finiteUnramifiedExtension D
      Kresidue d hd
    let _ : Finite ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K) U.field U.below) := U.finite
    (finiteNormSubgroup (concreteAbsoluteUnits K) (concreteAbsoluteBase K) U.field U.below).map
        (concreteBaseUnitsEquivFixed K).symm.toAddMonoidHom ≤
      unramifiedDivisibleSubgroup K d := by
  let G := concreteAbsoluteGalois K
  let A := concreteAbsoluteUnits K
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let K₀ := concreteAbsoluteBase K
  let Kfinite : FiniteAbstractField G := concreteFiniteAbstractBase K
  let Kresidue := Kfinite.toFiniteResidueAbstractField D
  let U : FiniteGaloisSubextension K₀ := by
    have h :=
      ClassFormation.DegreeData.finiteUnramifiedExtension D Kresidue d hd
    change FiniteGaloisSubextension K₀ at h
    exact h
  letI : Finite (K₀.toSubgroup ⧸ extensionSubgroup K₀ U.field U.below) := U.finite
  dsimp only

  let hUfinite : Finite
      (K₀.toSubgroup ⧸ extensionSubgroup K₀ U.field U.below) :=
    U.finite
  let hK₀finite : Finite
      ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) K₀ (le_baseField K₀)) :=
    Kfinite.finite
  let hUabsoluteFinite : Finite
      ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) U.field
          (le_baseField U.field)) :=
    relativeTowerQuotientFinite (baseField G) K₀ U.field U.below
      (le_baseField K₀)
  let Ufinite : FiniteAbstractField G := ⟨U.field, hUabsoluteFinite⟩
  let EU : FiniteAbstractFieldExtension G :=
    { field := Ufinite
      base := Kfinite
      below := U.below
      finiteQuotient := U.finite }

  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  change y ∈ finiteNormSubgroup A K₀ U.field U.below at hy
  rcases hy with ⟨a, rfl⟩

  have hres : (EU.residueDegree D : ℕ) = d := by
    have h :=
      ClassFormation.DegreeData.finiteUnramifiedExtension_residueDegree
        D Kresidue d hd
    change (EU.residueDegree D : ℕ) = d at h
    exact h
  have hvaluation :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        d • ((v.valuationAt Ufinite a : v.valueGroup) : ZHat) := by
    rw [← hres]
    exact (v.normalizedValuation_tower EU a).symm

  have hbase : K₀ = baseField G := by
    exact concreteAbsoluteBase_eq_base K
  let eBase : ambientFixedAddSubgroup A K₀ ≃+
      ambientFixedAddSubgroup A (baseField G) :=
    AddEquiv.addSubgroupCongr
      (congrArg (ambientFixedAddSubgroup A) hbase)
  let yBase : ambientFixedAddSubgroup A (baseField G) :=
    eBase (relativeNorm A K₀ U.field U.below a)

  let BaseFinite : FiniteAbstractField G :=
    FiniteAbstractField.base G
  have hyTransport :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        ((v.valuationAt BaseFinite yBase : v.valueGroup) : ZHat) := by
    apply valuationAt_coe_eq_of_closedSubgroup_eq v Kfinite BaseFinite hbase
    rfl
  have hyBase : yBase = concreteBaseUnitsEquiv K
      ((concreteBaseUnitsEquivFixed K).symm
        (relativeNorm A K₀ U.field U.below a)) := by
    apply Subtype.ext
    change (relativeNorm A K₀ U.field U.below a).1 =
      ((concreteBaseUnitsEquivFixed K)
        ((concreteBaseUnitsEquivFixed K).symm
          (relativeNorm A K₀ U.field U.below a))).1
    exact congrArg Subtype.val
      ((concreteBaseUnitsEquivFixed K).apply_symm_apply
        (relativeNorm A K₀ U.field U.below a)).symm
  have hnative :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        Int.castRingHom ZHat
          (concreteValuationMap K
            ((concreteBaseUnitsEquivFixed K).symm
              (relativeNorm A K₀ U.field U.below a))) := by
    rw [hyTransport, valuationAt_baseField_coe, hyBase]
    change concreteBaseValuation K
        (concreteBaseUnitsEquiv K
          ((concreteBaseUnitsEquivFixed K).symm
            (relativeNorm A K₀ U.field U.below a))) = _
    exact concreteBaseValuation_apply_unit K _

  change (d : ℤ) ∣ concreteValuationMap K
    ((concreteBaseUnitsEquivFixed K).symm
      (relativeNorm A K₀ U.field U.below a))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).1
  rw [← zHatReduction_int d hd]
  calc
    zHatReduction d hd
        (Int.castRingHom ZHat
          (concreteValuationMap K
            ((concreteBaseUnitsEquivFixed K).symm
              (relativeNorm A K₀ U.field U.below a)))) =
        zHatReduction d hd
          ((v.valuationAt Kfinite
            (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) := by
      simpa only using congrArg (zHatReduction d hd) hnative.symm
    _ = 0 := by
      rw [hvaluation, map_nsmul]
      simp

/-- The canonical unramified extension of positive degree supplies a finite
Galois subextension whose transported norm subgroup consists of elements with
valuation divisible by that degree. -/
theorem exists_unramifiedFiniteGaloisExtension_normSubgroup_map_le
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    ∃ U : FiniteGaloisSubextension (concreteAbsoluteBase K),
      let _ : Finite ((concreteAbsoluteBase K).toSubgroup ⧸
        extensionSubgroup (concreteAbsoluteBase K) U.field U.below) := U.finite
      (finiteNormSubgroup (concreteAbsoluteUnits K) (concreteAbsoluteBase K) U.field U.below).map
          (concreteBaseUnitsEquivFixed K).symm.toAddMonoidHom ≤
        unramifiedDivisibleSubgroup K d := by
  let A := concreteAbsoluteUnits K
  let B := concreteAbsoluteBase K
  let e := concreteBaseUnitsEquivFixed K
  let D := localResidueDatum K
  let Bfinite : FiniteAbstractField (concreteAbsoluteGalois K) :=
    concreteFiniteAbstractBase K
  let Bresidue := Bfinite.toFiniteResidueAbstractField D
  let U : FiniteGaloisSubextension B := by
    have h := D.finiteUnramifiedExtension Bresidue d hd
    change FiniteGaloisSubextension B at h
    exact h
  letI : Finite (B.toSubgroup ⧸ extensionSubgroup B U.field U.below) := U.finite
  refine ⟨U, ?_⟩
  simpa [A, B, e, D, Bfinite, Bresidue, U] using
    (finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup
      K d hd)


end LocalClassFieldTheory

namespace NT0349UnramifiedRealization
open ClassFormation CyclicCohomology

variable (K : Type) [Field K]

/-- Realize an abstract finite normal subgroup as an actual finite Galois fixed field. -/
noncomputable def fixedFieldOfFiniteGalois
    (U : FiniteGaloisSubextension (concreteAbsoluteBase K)) :
    IntermediateField K (SeparableClosure K) :=
  concreteAbstractFixedField K U.field

noncomputable instance fixedFieldOfFiniteGalois_finiteDimensional
    (U : FiniteGaloisSubextension (concreteAbsoluteBase K)) :
    FiniteDimensional K (fixedFieldOfFiniteGalois K U) := by
  have hfinite : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) U.field
        (le_baseField U.field)) := by
    have heq := concreteAbsoluteBase_eq_base K
    revert U
    rw [heq]
    intro U
    have hp : le_baseField U.field = U.below := Subsingleton.elim _ _
    rw [hp]
    exact U.finite
  exact LocalClassFieldTheory.concreteAbstractFixedField_finiteDimensional K U.field hfinite

noncomputable instance fixedFieldOfFiniteGalois_isGalois
    (U : FiniteGaloisSubextension (concreteAbsoluteBase K)) :
    IsGalois K (fixedFieldOfFiniteGalois K U) := by
  apply (InfiniteGalois.normal_iff_isGalois _).1
  rw [show (fixedFieldOfFiniteGalois K U).fixingSubgroup = U.field.toSubgroup by
    exact InfiniteGalois.fixingSubgroup_fixedField U.field]
  have hbase := concreteAbsoluteBase_eq_base K
  revert U
  rw [hbase]
  intro U
  have hnormal : ((U.field.toSubgroup).subgroupOf
      (⊤ : Subgroup (concreteAbsoluteGalois K))).Normal := by
    simpa [extensionSubgroup, baseField] using U.normal
  exact ⟨fun h hh k => (Subgroup.normal_subgroupOf_iff (le_top : U.field.toSubgroup ≤ ⊤)).mp hnormal h k hh (by trivial)⟩

end NT0349UnramifiedRealization

namespace NT0349UnramifiedRealization
open ClassFormation CyclicCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The abstract norm image of a finite Galois subgroup is the actual norm image of its fixed field. -/
theorem fixedFieldOfFiniteGalois_normSubgroup
    (U : FiniteGaloisSubextension (concreteAbsoluteBase K)) :
    letI : Finite ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K) U.field U.below) := U.finite
    (finiteNormSubgroup (concreteAbsoluteUnits K)
      (concreteAbsoluteBase K) U.field U.below).map
        (concreteBaseUnitsEquivFixed K).symm.toAddMonoidHom =
      (ClassFieldTheory.fieldNormSubgroup K (fixedFieldOfFiniteGalois K U)).toAddSubgroup := by
  letI : Finite ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K) U.field U.below) := U.finite
  letI : FiniteDimensional K (fixedFieldOfFiniteGalois K U) :=
    fixedFieldOfFiniteGalois_finiteDimensional K U
  letI : IsGalois K (fixedFieldOfFiniteGalois K U) :=
    fixedFieldOfFiniteGalois_isGalois K U
  let i : fixedFieldOfFiniteGalois K U →ₐ[K] SeparableClosure K :=
    (fixedFieldOfFiniteGalois K U).val
  have hfield : concreteFiniteFieldRange K (fixedFieldOfFiniteGalois K U) i =
      fixedFieldOfFiniteGalois K U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hsub : concreteClosedFixingSubgroup K
      (concreteFiniteFieldRange K (fixedFieldOfFiniteGalois K U) i) = U.field := by
    rw [hfield]
    exact concreteClosedFixingSubgroup_abstractFixedField K U.field
  have hle : concreteClosedFixingSubgroup_le_base K
      (concreteFiniteFieldRange K (fixedFieldOfFiniteGalois K U) i) =
      hsub ▸ U.below := Subsingleton.elim _ _
  simpa [hsub] using
    (concreteFiniteNormSubgroup_eq_fieldNormSubgroup K
      (fixedFieldOfFiniteGalois K U) i)

end NT0349UnramifiedRealization

#print axioms ClassFormation.DegreeData.finiteUnramifiedExtension_residueDegree
#print axioms ClassFormation.DegreeData.finiteUnramifiedExtension_quotient_commutative
#print axioms LocalClassFieldTheory.exists_unramifiedFiniteGaloisExtension_normSubgroup_map_le
#print axioms NT0349UnramifiedRealization.fixedFieldOfFiniteGalois_normSubgroup

end
end NT0349Inline_NT0349UnramifiedNormContainment


/-! ===== inlined from `NT0349UnramifiedFactor.lean` ===== -/

section NT0349Inline_NT0349UnramifiedFactor

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory ClassFormation

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The unramified factor of local existence holds: the canonical degree-`d`
unramified extension has norm subgroup contained in the valuation-`d`-divisible
subgroup.  Assembled from the abstract class-formation unramified construction
(`NT0349UnramifiedNormContainment.lean`) via the fixed-field realization
bridge. -/
theorem unramifiedFactorInput : UnramifiedFactorInput K := by
  intro d hd
  let D := localResidueDatum K
  let Kfinite : FiniteAbstractField (concreteAbsoluteGalois K) :=
    concreteFiniteAbstractBase K
  let Kresidue := Kfinite.toFiniteResidueAbstractField D
  let U : FiniteGaloisSubextension (concreteAbsoluteBase K) :=
    ClassFormation.DegreeData.finiteUnramifiedExtension D Kresidue d hd
  haveI : Finite ((concreteAbsoluteBase K).toSubgroup ⧸
      CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K) U.field U.below) :=
    U.finite
  have hU : (finiteNormSubgroup (concreteAbsoluteUnits K) (concreteAbsoluteBase K)
        U.field U.below).map (concreteBaseUnitsEquivFixed K).symm.toAddMonoidHom ≤
        _ :=
    finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup K d hd
  let U' : IntermediateField K (SeparableClosure K) :=
    NT0349UnramifiedRealization.fixedFieldOfFiniteGalois K U
  have hfield : concreteFiniteFieldRange K ↥U' U'.val = U' := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hsub : concreteClosedFixingSubgroup K
      (concreteFiniteFieldRange K ↥U' U'.val) = U.field := by
    rw [hfield]
    exact concreteClosedFixingSubgroup_abstractFixedField K U.field
  refine ⟨U', inferInstance, { is_comm := ⟨fun σ τ => ?_⟩ }, ?_⟩
  · -- commutativity of the Galois group of the unramified fixed field
    have h0 := ClassFormation.DegreeData.finiteUnramifiedExtension_quotient_commutative
      D Kresidue d hd
    have heq : CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K ↥U' U'.val))
        (concreteClosedFixingSubgroup_le_base K
          (concreteFiniteFieldRange K ↥U' U'.val)) =
        CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K) U.field U.below := by
      ext g
      rw [CyclicCohomology.mem_extensionSubgroup_iff,
        CyclicCohomology.mem_extensionSubgroup_iff, hsub]
    let e1 : ((concreteAbsoluteBase K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K)
          (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K ↥U' U'.val))
          (concreteClosedFixingSubgroup_le_base K
            (concreteFiniteFieldRange K ↥U' U'.val))) ≃*
        ((concreteAbsoluteBase K).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K) U.field U.below) :=
      QuotientGroup.quotientMulEquivOfEq heq
    have hcomm : IsMulCommutative ((concreteAbsoluteBase K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup (concreteAbsoluteBase K) U.field U.below) := h0
    let e := concreteFiniteQuotientEquivGal K ↥U' U'.val
    haveI := hcomm
    apply (e.symm.trans e1).injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  · intro a ha
    have hnorm := NT0349UnramifiedRealization.fixedFieldOfFiniteGalois_normSubgroup K U
    have hle := hnorm ▸ hU
    have h4 := hle ((Additive.mem_toAddSubgroup _ _).mpr ha)
    change (d : ℤ) ∣ concreteValuationMap K (Additive.ofMul a) at h4
    show (d : ℤ) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul a)
    rw [show concreteValuationMap K (Additive.ofMul a) =
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul a) from rfl] at h4
    exact h4

end
end NT0349Scratch

#print axioms NT0349Scratch.unramifiedFactorInput


end NT0349Inline_NT0349UnramifiedFactor


/-! ===== inlined from `NT0349Assembly.lean` ===== -/

section NT0349Inline_NT0349Assembly

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The full NT-0349 statement, conditional on the char-p local existence
input `LocalExistenceInput` (the only remaining gap).  The statement text is
identical to `Neukirch_ANT_V_3_Ex5.Neukirch.Chapter5.Exercises.exercise_3_5`. -/
theorem exercise_3_5_conditional (hexist : LocalExistenceInput K) (n : ℕ) :
    (∀ x a,
      primeFieldTruncatedWittMap p n
          (artinSchreierWittRootField p K n x)
          (wittNormResidueSymbol p K n x a) =
        artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a)) ∧
    (∀ x y a, wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n y a) ∧
    (∀ x a b, wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b) ∧
    (∀ x a, wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a) ∧
    (∀ x, (∀ a, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K) ∧
    (∀ a, (∀ x, wittNormResidueSymbol p K n x a = 0) ↔
      IsPpowUnit K p n a) :=
  ⟨fun x a => NT0349Partial.property_one n x a,
   fun x y a => property_two n x y a,
   fun x a b => NT0349Partial.property_three n x a b,
   fun x a => NT0349Partial.property_four n x a,
   fun x => NT0349Partial.property_five n x,
   fun a => NT0349Partial.property_six_of_norm_intersection n
     (fun a' => norm_intersection_subset_ppow hexist n a') a⟩

end
end NT0349Scratch

#print axioms NT0349Scratch.exercise_3_5_conditional


end NT0349Inline_NT0349Assembly


/-! ===== inlined from `NT0349Teichmuller.lean` ===== -/

section NT0349Inline_NT0349Teichmuller

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # NT0349: the Teichmüller section of a char-`p` local field

In equal characteristic `p`, the residue field of a complete discretely
valued field embeds into the valuation ring: the Teichmüller lift of `c` is
the limit of `a ^ q^n` for any lift `a` of `c`, where `q = #k`.  This is the
characteristic-`p` Cohen coefficient field. -/

namespace NT0349Teichmuller

noncomputable section
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Adic completeness of the valuation ring for the maximal-ideal-adic
topology, transferred from the `ValuationSubring` presentation. -/
theorem adicComplete : IsAdicComplete 𝓂[K] ↥𝒪[K] := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let v : Valuation K (ValuativeRel.ValueGroupWithZero K) := Valued.v
  let e := (OrderMonoidIso.unitsCongr
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).trans
      OrderMonoidIso.unitsWithZero
  letI : IsCyclic (ValuativeRel.ValueGroupWithZero K)ˣ :=
    e.toMulEquiv.isCyclic.mpr inferInstance
  letI : v.IsNontrivial :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).mp inferInstance
  letI : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
    Subgroup.isCyclic_of_le (show MonoidWithZeroHom.valueGroup
      v.toMonoidWithZeroHom ≤ ⊤ from le_top)
  letI : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  have h := ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
    (K := K)
  exact h

/-- The residue field of a char-`p` valuation ring has characteristic `p`. -/
private theorem charP_residue : CharP 𝓀[K] p := by
  have hp0 : (p : 𝓀[K]) = 0 := by
    have h1 : (p : ↥𝒪[K]) = 0 := by
      apply Subtype.ext
      change ((p : ℕ) : K) = 0
      exact CharP.cast_eq_zero K p
    rw [show (p : 𝓀[K]) = IsLocalRing.residue ↥𝒪[K] (p : ↥𝒪[K]) from by
      rw [map_natCast]]
    rw [h1, map_zero]
  have hdvd : ringChar 𝓀[K] ∣ p := ringChar.dvd hp0
  have hprime := (Fact.out : p.Prime)
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h
  · exfalso
    have h2 : ((1 : ℕ) : 𝓀[K]) = 0 := by
      have hcharp := ringChar.charP 𝓀[K]
      rw [CharP.cast_eq_zero_iff 𝓀[K] (ringChar 𝓀[K]) 1, h]
    rw [Nat.cast_one] at h2
    exact one_ne_zero h2
  · exact h ▸ ringChar.charP 𝓀[K]

private instance : Fintype 𝓀[K] := Fintype.ofFinite _

/-- The residue cardinality. -/
private abbrev qK : ℕ := Nat.card 𝓀[K]

private theorem one_lt_qK : 1 < qK K := Finite.one_lt_card

include p in
/-- Every residue element is its own `q`-th power. -/
private theorem pow_qK_self (x : 𝓀[K]) : x ^ qK K = x := by
  haveI := charP_residue p K
  rw [show qK K = Fintype.card 𝓀[K] from Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- The residue cardinality is a power of the residue characteristic. -/
private theorem qK_eq : ∃ f : ℕ, qK K = p ^ f := by
  haveI := charP_residue p K
  obtain ⟨f, -, hf⟩ := FiniteField.card 𝓀[K] p
  exact ⟨f, by
    show Nat.card 𝓀[K] = p ^ (f : ℕ)
    rwa [Nat.card_eq_fintype_card]⟩

/-- The residue field's dimension over the prime field. -/
private def fK : ℕ := Classical.choose (qK_eq p K)

private theorem fK_spec : qK K = p ^ fK p K :=
  Classical.choose_spec (qK_eq p K)

/-- In characteristic `p`, raising to `q ^ n` is a ring homomorphism. -/
private def powQK (n : ℕ) : ↥𝒪[K] →+* ↥𝒪[K] := by
  haveI : CharP ↥𝒪[K] p := CharP.subring K p 𝒪[K]
  exact iterateFrobenius ↥𝒪[K] p (fK p K * n)

private theorem powQK_apply (n : ℕ) (x : ↥𝒪[K]) :
    powQK p K n x = x ^ qK K ^ n := by
  haveI : CharP ↥𝒪[K] p := CharP.subring K p 𝒪[K]
  rw [powQK, iterateFrobenius_def, fK_spec, ← pow_mul]

/-- Lift along the surjective residue map. -/
private def liftOf (c : 𝓀[K]) : ↥𝒪[K] :=
  Classical.choose (IsLocalRing.residue_surjective (R := ↥𝒪[K]) c)

private theorem res_liftOf (c : 𝓀[K]) :
    IsLocalRing.residue ↥𝒪[K] (liftOf K c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective (R := ↥𝒪[K]) c)

/-- Elements with equal residue are congruent modulo the maximal ideal. -/
private theorem sub_mem_mI_of_res_eq {x y : ↥𝒪[K]}
    (h : IsLocalRing.residue ↥𝒪[K] x = IsLocalRing.residue ↥𝒪[K] y) :
    x - y ∈ 𝓂[K] := by
  have h0 : IsLocalRing.residue ↥𝒪[K] (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact (IsLocalRing.residue_eq_zero_iff _).mp h0

/-- Raising a maximal-ideal element to the `q ^ n`-th power lands in
`𝔪 ^ (q ^ n)`. -/
private theorem pow_mem_mI_pow {x : ↥𝒪[K]} (n : ℕ)
    (h : x ∈ 𝓂[K]) : x ^ qK K ^ n ∈ 𝓂[K] ^ (qK K ^ n) :=
  Ideal.pow_mem_pow h _

/-- The powering sequence whose limit is the Teichmüller lift. -/
private def teichSeq (c : 𝓀[K]) : ℕ → ↥𝒪[K] := fun n => powQK p K n (liftOf K c)

/-- Consecutive terms of the Teichmüller sequence are congruent to
increasing depth. -/
private theorem teichSeq_succ_sub_mem (c : 𝓀[K]) (n : ℕ) :
    teichSeq p K c (n + 1) - teichSeq p K c n ∈ 𝓂[K] ^ (n + 1) := by
  have hcongr : (liftOf K c) ^ qK K - liftOf K c ∈ 𝓂[K] := by
    apply sub_mem_mI_of_res_eq
    rw [map_pow, res_liftOf, pow_qK_self]
  have h := pow_mem_mI_pow K n hcongr
  have hpow : powQK p K (n + 1) (liftOf K c) = powQK p K n ((liftOf K c) ^ qK K) := by
    rw [powQK_apply, powQK_apply, ← pow_mul, pow_succ']
  have hstep : teichSeq p K c (n + 1) - teichSeq p K c n =
      powQK p K n ((liftOf K c) ^ qK K - liftOf K c) := by
    rw [teichSeq, teichSeq, hpow, ← map_sub]
  rw [hstep, powQK_apply]
  exact (Ideal.pow_le_pow_right (I := 𝓂[K])
    (calc n + 1 ≤ 2 ^ n := (Nat.lt_two_pow_self : n < 2 ^ n)
      _ ≤ qK K ^ n := Nat.pow_le_pow_left (one_lt_qK K) n)) h

/-- The Teichmüller sequence is adically Cauchy, membership form. -/
private theorem teichSeq_cauchy' (c : 𝓀[K]) :
    ∀ {m n : ℕ}, m ≤ n → teichSeq p K c m - teichSeq p K c n ∈ 𝓂[K] ^ m := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      have hs := teichSeq_succ_sub_mem p K c (m + k)
      have hs' : teichSeq p K c (m + k) - teichSeq p K c (m + k + 1) ∈ 𝓂[K] ^ m := by
        have hh := (Ideal.pow_le_pow_right (I := 𝓂[K]) (by omega : m ≤ m + k + 1)) hs
        simpa only [neg_sub] using (𝓂[K] ^ m).neg_mem hh
      have hh := (𝓂[K] ^ m).add_mem
        (ih (by omega) : teichSeq p K c m - teichSeq p K c (m + k) ∈ 𝓂[K] ^ m) hs'
      convert hh using 1 <;> ring

/-- The Teichmüller sequence is adically Cauchy. -/
private theorem teichSeq_cauchy (c : 𝓀[K]) :
    ∀ {m n : ℕ}, m ≤ n →
      teichSeq p K c m ≡ teichSeq p K c n [SMOD (𝓂[K] ^ m • ⊤ : Submodule ↥𝒪[K] ↥𝒪[K])] := by
  intro m n hmn
  simpa [SModEq.sub_mem] using teichSeq_cauchy' p K c hmn

/-- The Teichmüller lift: the adic limit of the powering sequence. -/
private def teichLift (c : 𝓀[K]) : ↥𝒪[K] := by
  haveI := adicComplete K
  exact Classical.choose (IsPrecomplete.prec inferInstance
    (f := teichSeq p K c) (teichSeq_cauchy p K c))

private theorem teichLift_spec (c : 𝓀[K]) (n : ℕ) :
    teichSeq p K c n - teichLift p K c ∈ 𝓂[K] ^ n := by
  unfold teichLift
  haveI := adicComplete K
  have h := Classical.choose_spec (IsPrecomplete.prec inferInstance
    (f := teichSeq p K c) (teichSeq_cauchy p K c)) n
  simpa [SModEq.sub_mem] using h

/-- Adically agreeing everywhere means equal. -/
theorem eq_of_forall_mem {x y : ↥𝒪[K]}
    (h : ∀ n, x - y ∈ 𝓂[K] ^ n) : x = y := by
  haveI := adicComplete K
  apply (IsHausdorff.eq_iff_smodEq (I := 𝓂[K])).2
  intro n
  simpa [SModEq.sub_mem] using h n

/-- Congruent lifts stay congruent under the powering map. -/
private theorem powQK_congr {a b : ↥𝒪[K]} {n : ℕ}
    (h : a - b ∈ 𝓂[K]) : powQK p K n a - powQK p K n b ∈ 𝓂[K] ^ (n + 1) := by
  rw [← map_sub, powQK_apply]
  exact (Ideal.pow_le_pow_right (I := 𝓂[K])
    (calc n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      _ ≤ qK K ^ n := Nat.pow_le_pow_left (one_lt_qK K) n))
    (pow_mem_mI_pow K n h)

/-- The zero-th stage lift of a sum is congruent to the sum of the lifts. -/
private theorem liftOf_add_congr (c d : 𝓀[K]) :
    liftOf K (c + d) - (liftOf K c + liftOf K d) ∈ 𝓂[K] := by
  apply sub_mem_mI_of_res_eq
  rw [res_liftOf, map_add, res_liftOf, res_liftOf]

/-- The zero-th stage lift of a product is congruent to the product of the
lifts. -/
private theorem liftOf_mul_congr (c d : 𝓀[K]) :
    liftOf K (c * d) - (liftOf K c * liftOf K d) ∈ 𝓂[K] := by
  apply sub_mem_mI_of_res_eq
  rw [res_liftOf, map_mul, res_liftOf, res_liftOf]

/-- Products of adically converging sequences converge to the product. -/
theorem mul_mem_mI_pow_of_cong {x x' y y' : ↥𝒪[K]} {n : ℕ}
    (hx : x - x' ∈ 𝓂[K] ^ n) (hy : y - y' ∈ 𝓂[K] ^ n) :
    x * y - x' * y' ∈ 𝓂[K] ^ n := by
  have h1 : x * (y - y') ∈ 𝓂[K] ^ n := (𝓂[K] ^ n).mul_mem_left x hy
  have h2 : (x - x') * y' ∈ 𝓂[K] ^ n := (𝓂[K] ^ n).mul_mem_right y' hx
  have := (𝓂[K] ^ n).add_mem h1 h2
  convert this using 1 <;> ring

/-- Sums of adically converging sequences converge to the sum. -/
theorem add_mem_mI_pow_of_cong {x x' y y' : ↥𝒪[K]} {n : ℕ}
    (hx : x - x' ∈ 𝓂[K] ^ n) (hy : y - y' ∈ 𝓂[K] ^ n) :
    x + y - (x' + y') ∈ 𝓂[K] ^ n := by
  have := (𝓂[K] ^ n).add_mem hx hy
  convert this using 1 <;> ring

/-- The Teichmüller lift preserves residue. -/
private theorem teichLift_residue (c : 𝓀[K]) :
    IsLocalRing.residue ↥𝒪[K] (teichLift p K c) = c := by
  have h := teichLift_spec p K c 1
  have hres : IsLocalRing.residue ↥𝒪[K] (teichSeq p K c 1) =
      IsLocalRing.residue ↥𝒪[K] (teichLift p K c) := by
    have h0 : IsLocalRing.residue ↥𝒪[K] (teichSeq p K c 1 - teichLift p K c) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (pow_one 𝓂[K] ▸ h)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [← hres]
  rw [teichSeq, powQK_apply, pow_one, map_pow, res_liftOf, pow_qK_self]

/-- The Teichmüller lift of zero is zero. -/
private theorem teichLift_zero : teichLift p K (0 : 𝓀[K]) = 0 := by
  apply eq_of_forall_mem
  intro n
  have h1 := teichLift_spec p K 0 n
  have h2 : teichSeq p K (0 : 𝓀[K]) n - (0 : ↥𝒪[K]) ∈ 𝓂[K] ^ n := by
    have h0 : liftOf K (0 : 𝓀[K]) ∈ 𝓂[K] := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      rw [res_liftOf]
    have hsub : (liftOf K (0 : 𝓀[K])) ^ qK K ^ n ∈ 𝓂[K] ^ (qK K ^ n) :=
      pow_mem_mI_pow K n h0
    have hle : 𝓂[K] ^ (qK K ^ n) ≤ 𝓂[K] ^ n := Ideal.pow_le_pow_right
      (calc n ≤ 2 ^ n := ((Nat.lt_two_pow_self : n < 2 ^ n)).le
        _ ≤ qK K ^ n := Nat.pow_le_pow_left (one_lt_qK K) n)
    rw [teichSeq, powQK_apply, sub_zero]
    exact hle hsub
  have := (𝓂[K] ^ n).sub_mem h2 h1
  convert this using 1 <;> ring

/-- The Teichmüller lift of one is one. -/
private theorem teichLift_one : teichLift p K (1 : 𝓀[K]) = 1 := by
  apply eq_of_forall_mem K (y := 1)
  intro n
  have h1 := teichLift_spec p K 1 n
  have h2 : teichSeq p K (1 : 𝓀[K]) n - (1 : ↥𝒪[K]) ∈ 𝓂[K] ^ n := by
    have h0 : liftOf K (1 : 𝓀[K]) - 1 ∈ 𝓂[K] := by
      apply sub_mem_mI_of_res_eq
      rw [res_liftOf, map_one]
    have hcong : powQK p K n (liftOf K (1 : 𝓀[K])) - powQK p K n 1 ∈
        𝓂[K] ^ (n + 1) := powQK_congr p K h0
    rw [map_one] at hcong
    have hle : 𝓂[K] ^ (n + 1) ≤ 𝓂[K] ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    rw [teichSeq]
    exact hle hcong
  have := (𝓂[K] ^ n).sub_mem h2 h1
  convert this using 1 <;> ring

/-- The Teichmüller lift is multiplicative. -/
private theorem teichLift_mul (c d : 𝓀[K]) :
    teichLift p K (c * d) = teichLift p K c * teichLift p K d := by
  apply eq_of_forall_mem K
  intro n
  have hcd := teichLift_spec p K (c * d) n
  have hc := teichLift_spec p K c n
  have hd := teichLift_spec p K d n
  have hcong : teichSeq p K (c * d) n - teichSeq p K c n * teichSeq p K d n ∈
      𝓂[K] ^ (n + 1) := by
    rw [teichSeq, teichSeq, teichSeq, ← map_mul]
    exact powQK_congr p K (liftOf_mul_congr K c d)
  have h1 : teichSeq p K (c * d) n - teichSeq p K c n * teichSeq p K d n ∈
      𝓂[K] ^ n :=
    (Ideal.pow_le_pow_right (I := 𝓂[K]) (Nat.le_succ n)) hcong
  have h2 := mul_mem_mI_pow_of_cong K (x := teichSeq p K c n) (x' := teichLift p K c)
    (y := teichSeq p K d n) (y' := teichLift p K d) hc hd
  have := (𝓂[K] ^ n).sub_mem h1 ((𝓂[K] ^ n).sub_mem hcd h2)
  convert this using 1 <;> ring

/-- The Teichmüller lift is additive. -/
private theorem teichLift_add (c d : 𝓀[K]) :
    teichLift p K (c + d) = teichLift p K c + teichLift p K d := by
  apply eq_of_forall_mem K
  intro n
  have hcd := teichLift_spec p K (c + d) n
  have hc := teichLift_spec p K c n
  have hd := teichLift_spec p K d n
  have hcong : teichSeq p K (c + d) n - (teichSeq p K c n + teichSeq p K d n) ∈
      𝓂[K] ^ (n + 1) := by
    rw [teichSeq, teichSeq, teichSeq, ← map_add]
    exact powQK_congr p K (liftOf_add_congr K c d)
  have h1 : teichSeq p K (c + d) n - (teichSeq p K c n + teichSeq p K d n) ∈
      𝓂[K] ^ n :=
    (Ideal.pow_le_pow_right (I := 𝓂[K]) (Nat.le_succ n)) hcong
  have h2 := add_mem_mI_pow_of_cong K (x := teichSeq p K c n) (x' := teichLift p K c)
    (y := teichSeq p K d n) (y' := teichLift p K d) hc hd
  have := (𝓂[K] ^ n).sub_mem h1 ((𝓂[K] ^ n).sub_mem hcd h2)
  convert this using 1 <;> ring

/-- The Teichmüller section of a char-`p` local field: a ring embedding of
the residue field into the valuation ring, splitting the residue map. -/
def teichmullerSection : 𝓀[K] →+* ↥𝒪[K] where
  toFun := teichLift p K
  map_zero' := teichLift_zero p K
  map_one' := teichLift_one p K
  map_add' := teichLift_add p K
  map_mul' := teichLift_mul p K

/-- The Teichmüller section splits the residue map. -/
theorem teichmullerSection_residue (c : 𝓀[K]) :
    IsLocalRing.residue ↥𝒪[K] (teichmullerSection p K c) = c :=
  teichLift_residue p K c

/-- The Teichmüller section composed with the residue map is the identity. -/
theorem residue_comp_teichmullerSection :
    (IsLocalRing.residue ↥𝒪[K]).comp (teichmullerSection p K) = RingHom.id 𝓀[K] :=
  RingHom.ext (teichmullerSection_residue p K)

/-- The Teichmüller section into the field. -/
noncomputable def teichmullerField : 𝓀[K] →+* K :=
  (𝒪[K].subtype).comp (teichmullerSection p K)

end
end NT0349Teichmuller

#print axioms NT0349Teichmuller.teichmullerSection


end NT0349Inline_NT0349Teichmuller


/-! ===== inlined from `NT0349CohenIso.lean` ===== -/

section NT0349Inline_NT0349CohenIso

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # NT0349: the char-`p` Cohen structure theorem

A complete discretely valued field `K` of equal characteristic `p` with
finite residue field `k` is isomorphic to `k⸨X⸩`.  The ring equivalence
`k⟦X⟧ ≃+* 𝒪[K]` sends `X` to a chosen uniformizer and restricts to the
Teichmüller section on coefficients; it is built adically (no topology):
the forward evaluation map takes a power series to the adic limit of its
partial sums, and the inverse digit map is defined by the recursive
remainder division. -/

namespace NT0349Teichmuller

open scoped ValuativeRel

noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- An element of the valuation ring of valuation one, i.e. a uniformizer. -/
abbrev IsUniformizerInt (ϖ : ↥𝒪[K]) : Prop := Irreducible ϖ

/-- The maximal ideal is generated by any uniformizer. -/
theorem maximalIdeal_eq_span_uniformizer {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    𝓂[K] = Ideal.span {ϖ} := hϖ.maximalIdeal_eq

/-- Powers of the maximal ideal are generated by powers of a uniformizer. -/
theorem maximalIdeal_pow_eq_span_uniformizer_pow {ϖ : ↥𝒪[K]}
    (hϖ : Irreducible ϖ) (n : ℕ) :
    𝓂[K] ^ n = Ideal.span {ϖ ^ n} := by
  rw [maximalIdeal_eq_span_uniformizer K hϖ, Ideal.span_singleton_pow]

/-- Division by a uniformizer on the maximal ideal. -/
noncomputable def uniformizerDiv {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (x : ↥𝒪[K]) (hx : x ∈ 𝓂[K]) : ↥𝒪[K] :=
  Classical.choose (Ideal.mem_span_singleton.mp
    (maximalIdeal_eq_span_uniformizer K hϖ ▸ hx))

theorem uniformizerDiv_spec {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (x : ↥𝒪[K]) (hx : x ∈ 𝓂[K]) :
    uniformizerDiv K hϖ x hx * ϖ = x := by
  have h := Classical.choose_spec (Ideal.mem_span_singleton.mp
    (maximalIdeal_eq_span_uniformizer K hϖ ▸ hx))
  rw [mul_comm]
  exact h.symm

include p in
/-- The recursive remainder sequence for the Cohen digit expansion. -/
noncomputable def cohenRemainder {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (x : ↥𝒪[K]) :
    ℕ → ↥𝒪[K] :=
  Nat.rec (motive := fun _ => ↥𝒪[K]) x (fun _ ih =>
    uniformizerDiv K hϖ (ih -
      teichmullerSection p K (IsLocalRing.residue ↥𝒪[K] ih)) (by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      rw [map_sub, teichmullerSection_residue p K, sub_self]))

include p in
/-- The Cohen digit sequence of an element. -/
noncomputable def cohenDigits {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (x : ↥𝒪[K]) : ℕ → 𝓀[K] :=
  fun n => IsLocalRing.residue ↥𝒪[K] (cohenRemainder p K hϖ x n)

include p in
/-- The remainder decomposes one step. -/
theorem cohenRemainder_step {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (x : ↥𝒪[K])
    (n : ℕ) :
    cohenRemainder p K hϖ x n =
      teichmullerSection p K (cohenDigits p K hϖ x n) +
        ϖ * cohenRemainder p K hϖ x (n + 1) := by
  have hmem : cohenRemainder p K hϖ x n -
      teichmullerSection p K (IsLocalRing.residue ↥𝒪[K] (cohenRemainder p K hϖ x n))
        ∈ 𝓂[K] := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_sub, teichmullerSection_residue p K, sub_self]
  show cohenRemainder p K hϖ x n =
    teichmullerSection p K (IsLocalRing.residue ↥𝒪[K] (cohenRemainder p K hϖ x n)) +
      ϖ * cohenRemainder p K hϖ x (n + 1)
  have hrec : cohenRemainder p K hϖ x (n + 1) =
      uniformizerDiv K hϖ (cohenRemainder p K hϖ x n -
        teichmullerSection p K (IsLocalRing.residue ↥𝒪[K] (cohenRemainder p K hϖ x n)))
        hmem := rfl
  rw [hrec, mul_comm (ϖ) _, uniformizerDiv_spec K hϖ]
  ring

include p in
/-- The finite Cohen expansion with remainder: every element is its digit
partial sum plus `ϖⁿ` times the `n`-th remainder. -/
theorem cohen_expansion {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (x : ↥𝒪[K]) (n : ℕ) :
    x = (∑ i ∈ Finset.range n,
      teichmullerSection p K (cohenDigits p K hϖ x i) * ϖ ^ i) +
        ϖ ^ n * cohenRemainder p K hϖ x n := by
  induction n with
  | zero => simp [cohenRemainder]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      conv_lhs => rw [ih]
      conv_lhs => rw [cohenRemainder_step p K hϖ x n]
      rw [pow_succ]
      ring

/-- Partial sums of the Teichmüller evaluation of a power series at the
uniformizer. -/
private def cohenPartialSum {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) (n : ℕ) : ↥𝒪[K] :=
  ∑ i ∈ Finset.range n, teichmullerSection p K (PowerSeries.coeff i f) * ϖ ^ i

include p in
/-- The partial sums are adically Cauchy. -/
private theorem cohenPartialSum_cauchy {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) :
    ∀ {m n : ℕ}, m ≤ n →
      cohenPartialSum p K hϖ f m - cohenPartialSum p K hϖ f n ∈ 𝓂[K] ^ m := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      have hs : cohenPartialSum p K hϖ f (m + k + 1) -
          cohenPartialSum p K hϖ f (m + k) ∈ 𝓂[K] ^ (m + k) := by
        rw [cohenPartialSum, cohenPartialSum, Finset.sum_range_succ_sub_sum]
        have hϖn : ϖ ^ (m + k) ∈ 𝓂[K] ^ (m + k) := by
          rw [maximalIdeal_pow_eq_span_uniformizer_pow K hϖ]
          exact Ideal.mem_span_singleton_self _
        exact (𝓂[K] ^ (m + k)).mul_mem_left _ hϖn
      have hs' : cohenPartialSum p K hϖ f (m + k) -
          cohenPartialSum p K hϖ f (m + k + 1) ∈ 𝓂[K] ^ m := by
        have hh := (Ideal.pow_le_pow_right (I := 𝓂[K]) (by omega : m ≤ m + k)) hs
        simpa only [neg_sub] using (𝓂[K] ^ m).neg_mem hh
      have hh := (𝓂[K] ^ m).add_mem
        (ih (by omega) : cohenPartialSum p K hϖ f m -
          cohenPartialSum p K hϖ f (m + k) ∈ 𝓂[K] ^ m) hs'
      convert hh using 1 <;> ring

/-- The evaluation of a power series at the uniformizer: the adic limit of
the Teichmüller partial sums. -/
private def cohenEvalFun {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) : ↥𝒪[K] := by
  haveI := adicComplete K
  exact Classical.choose (IsPrecomplete.prec (I := 𝓂[K]) inferInstance
    (f := cohenPartialSum p K hϖ f) (by
      intro m n hmn
      simpa [SModEq.sub_mem] using cohenPartialSum_cauchy p K hϖ f hmn))

include p in
/-- The evaluation is the adic limit of its partial sums. -/
private theorem cohenEvalFun_spec {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) (n : ℕ) :
    cohenPartialSum p K hϖ f n - cohenEvalFun p K hϖ f ∈ 𝓂[K] ^ n := by
  haveI := adicComplete K
  unfold cohenEvalFun
  have h := Classical.choose_spec (IsPrecomplete.prec (I := 𝓂[K]) inferInstance
    (f := cohenPartialSum p K hϖ f) (by
      intro m n hmn
      simpa [SModEq.sub_mem] using cohenPartialSum_cauchy p K hϖ f hmn)) n
  simpa [SModEq.sub_mem] using h

include p in
/-- The evaluation of the constant series. -/
private theorem cohenEvalFun_C {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (c : 𝓀[K]) :
    cohenEvalFun p K hϖ (PowerSeries.C c) = teichmullerSection p K c := by
  apply eq_of_forall_mem K
  intro n
  have h1 := cohenEvalFun_spec p K hϖ (PowerSeries.C c) (n + 1)
  have h2 : cohenPartialSum p K hϖ (PowerSeries.C c) (n + 1) -
      teichmullerSection p K c ∈ 𝓂[K] ^ n := by
    have hconst : cohenPartialSum p K hϖ (PowerSeries.C c) (n + 1) =
        teichmullerSection p K c := by
      rw [cohenPartialSum, Finset.sum_eq_single 0 (fun i hi h0 => by
        rw [PowerSeries.coeff_C, if_neg h0, map_zero, zero_mul]) (by
        intro h
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]
      rw [PowerSeries.coeff_C, if_pos rfl, pow_zero, mul_one]
    rw [hconst, sub_self]
    exact zero_mem _
  have hle : 𝓂[K] ^ (n + 1) ≤ 𝓂[K] ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
  have := (𝓂[K] ^ n).sub_mem h2 (hle h1)
  convert this using 1 <;> ring



include p in
/-- The partial sums equal the truncated polynomial evaluation. -/
private theorem cohenPartialSum_eq {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) (n : ℕ) :
    cohenPartialSum p K hϖ f n =
      Polynomial.eval₂ (teichmullerSection p K) ϖ (PowerSeries.trunc n f) := by
  rw [cohenPartialSum, PowerSeries.eval₂_trunc_eq_sum_range]

include p in
/-- Multiplicativity of the partial sums up to `𝔪ⁿ`. -/
private theorem cohenPartialSum_mul_congr {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f g : PowerSeries 𝓀[K]) (n : ℕ) :
    cohenPartialSum p K hϖ (f * g) n -
      cohenPartialSum p K hϖ f n * cohenPartialSum p K hϖ g n ∈ 𝓂[K] ^ n := by
  rw [cohenPartialSum_eq, cohenPartialSum_eq, cohenPartialSum_eq,
    ← Polynomial.eval₂_mul, ← Polynomial.eval₂_sub]
  obtain ⟨Q, hQ⟩ := (Polynomial.X_pow_dvd_iff (f := PowerSeries.trunc n (f * g) -
      PowerSeries.trunc n f * PowerSeries.trunc n g) (n := n)).mpr (by
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, sub_eq_zero]
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have hij' : i + j = d := Finset.mem_antidiagonal.mp hij
    have hi : i < n := by omega
    have hj : j < n := by omega
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi, if_pos hj])
  rw [hQ, Polynomial.eval₂_mul]
  have hX : Polynomial.eval₂ (teichmullerSection p K) ϖ (Polynomial.X ^ n) =
      ϖ ^ n := by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [hX]
  apply Ideal.mul_mem_right
  rw [maximalIdeal_pow_eq_span_uniformizer_pow K hϖ]
  exact Ideal.mem_span_singleton_self _

/-- The evaluation of a power series at the uniformizer as a ring
homomorphism. -/
noncomputable def cohenEval {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    PowerSeries 𝓀[K] →+* ↥𝒪[K] where
  toFun := cohenEvalFun p K hϖ
  map_zero' := by
    apply eq_of_forall_mem K
    intro n
    have h1 := cohenEvalFun_spec p K hϖ 0 n
    have h2 : cohenPartialSum p K hϖ 0 n - (0 : ↥𝒪[K]) ∈ 𝓂[K] ^ n := by
      have hconst : cohenPartialSum p K hϖ 0 n = 0 := by
        rw [cohenPartialSum]
        apply Finset.sum_eq_zero
        intro i hi
        simp
      rw [hconst, zero_sub]
      exact (𝓂[K] ^ n).neg_mem (zero_mem _)
    have := (𝓂[K] ^ n).sub_mem h2 h1
    convert this using 1 <;> ring
  map_one' := by
    rw [show (1 : PowerSeries 𝓀[K]) = PowerSeries.C (1 : 𝓀[K]) from
      PowerSeries.ext (congrFun rfl)]
    rw [cohenEvalFun_C p K hϖ 1]
    exact map_one _
  map_add' := fun f g => by
    apply eq_of_forall_mem K
    intro n
    have hfg := cohenEvalFun_spec p K hϖ (f + g) n
    have hf := cohenEvalFun_spec p K hϖ f n
    have hg := cohenEvalFun_spec p K hϖ g n
    have hsum : cohenPartialSum p K hϖ (f + g) n =
        cohenPartialSum p K hϖ f n + cohenPartialSum p K hϖ g n := by
      rw [cohenPartialSum, cohenPartialSum, cohenPartialSum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_add, map_add, add_mul]
    have h2 : cohenPartialSum p K hϖ (f + g) n -
        (cohenPartialSum p K hϖ f n + cohenPartialSum p K hϖ g n) ∈
        𝓂[K] ^ n := by
      rw [hsum, sub_self]
      exact zero_mem _
    have h3 : (cohenPartialSum p K hϖ f n + cohenPartialSum p K hϖ g n) -
        (cohenEvalFun p K hϖ f + cohenEvalFun p K hϖ g) ∈ 𝓂[K] ^ n :=
      add_mem_mI_pow_of_cong K hf hg
    have := (𝓂[K] ^ n).sub_mem h2 ((𝓂[K] ^ n).sub_mem hfg h3)
    convert this using 1 <;> ring
  map_mul' := fun f g => by
    apply eq_of_forall_mem K
    intro n
    have hfg := cohenEvalFun_spec p K hϖ (f * g) n
    have hf := cohenEvalFun_spec p K hϖ f n
    have hg := cohenEvalFun_spec p K hϖ g n
    have h2 := cohenPartialSum_mul_congr p K hϖ f g n
    have h3 : (cohenPartialSum p K hϖ f n * cohenPartialSum p K hϖ g n) -
        (cohenEvalFun p K hϖ f * cohenEvalFun p K hϖ g) ∈ 𝓂[K] ^ n :=
      mul_mem_mI_pow_of_cong K hf hg
    have := (𝓂[K] ^ n).sub_mem h2 ((𝓂[K] ^ n).sub_mem hfg h3)
    convert this using 1 <;> ring

/-- The evaluation of the constant series. -/
theorem cohenEval_C {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (c : 𝓀[K]) :
    cohenEval p K hϖ (PowerSeries.C c) = teichmullerSection p K c :=
  cohenEvalFun_C p K hϖ c

/-- The evaluation of `X` is the uniformizer. -/
theorem cohenEval_X {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    cohenEval p K hϖ PowerSeries.X = ϖ := by
  apply eq_of_forall_mem K
  intro n
  show cohenEvalFun p K hϖ PowerSeries.X - ϖ ∈ 𝓂[K] ^ n
  have h1 := cohenEvalFun_spec p K hϖ PowerSeries.X (n + 2)
  have h2 : cohenPartialSum p K hϖ PowerSeries.X (n + 2) - ϖ ∈ 𝓂[K] ^ n := by
    have hconst : cohenPartialSum p K hϖ PowerSeries.X (n + 2) = ϖ := by
      rw [cohenPartialSum, Finset.sum_eq_single 1 (fun i hi h0 => by
        rw [PowerSeries.coeff_X, if_neg h0, map_zero, zero_mul]) (by
        intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [PowerSeries.coeff_X, if_pos rfl, map_one, one_mul, pow_one]
    rw [hconst, sub_self]
    exact zero_mem _
  have hle : 𝓂[K] ^ (n + 2) ≤ 𝓂[K] ^ n := Ideal.pow_le_pow_right (by omega)
  have := (𝓂[K] ^ n).sub_mem h2 (hle h1)
  convert this using 1 <;> ring

include p in
/-- The evaluation is surjective: every element is the evaluation of its
digit series. -/
theorem cohenEval_surjective {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    Function.Surjective (cohenEval p K hϖ) := by
  intro x
  refine ⟨PowerSeries.mk (cohenDigits p K hϖ x), ?_⟩
  apply eq_of_forall_mem K
  intro n
  show cohenEvalFun p K hϖ (PowerSeries.mk (cohenDigits p K hϖ x)) - x ∈ 𝓂[K] ^ n
  have h1 := cohenEvalFun_spec p K hϖ (PowerSeries.mk (cohenDigits p K hϖ x)) n
  have h2 : cohenPartialSum p K hϖ (PowerSeries.mk (cohenDigits p K hϖ x)) n -
      x ∈ 𝓂[K] ^ n := by
    have hS : cohenPartialSum p K hϖ (PowerSeries.mk (cohenDigits p K hϖ x)) n =
        ∑ i ∈ Finset.range n, teichmullerSection p K (cohenDigits p K hϖ x i) *
          ϖ ^ i := by
      rw [cohenPartialSum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [PowerSeries.coeff_mk]
    have hx := cohen_expansion p K hϖ x n
    rw [hS]
    have hmem : ϖ ^ n * cohenRemainder p K hϖ x n ∈ 𝓂[K] ^ n := by
      rw [mul_comm]
      apply (𝓂[K] ^ n).mul_mem_left
      rw [maximalIdeal_pow_eq_span_uniformizer_pow K hϖ]
      exact Ideal.mem_span_singleton_self _
    have hmem' : -(ϖ ^ n * cohenRemainder p K hϖ x n) ∈ 𝓂[K] ^ n :=
      (𝓂[K] ^ n).neg_mem hmem
    convert hmem' using 1
    conv_lhs =>
      arg 2
      rw [hx]
    ring
  have := (𝓂[K] ^ n).sub_mem h2 h1
  convert this using 1 <;> ring

include p in
/-- A series whose evaluation vanishes has vanishing constant coefficient:
the residue of the evaluation is the constant coefficient. -/
private theorem cohenEval_constantCoeff_eq_zero {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    {f : PowerSeries 𝓀[K]} (hf : cohenEval p K hϖ f = 0) :
    PowerSeries.constantCoeff f = 0 := by
  have hsplit := PowerSeries.eq_X_mul_shift_add_const f
  have heval : ϖ * cohenEval p K hϖ (PowerSeries.mk fun i =>
        PowerSeries.coeff (i + 1) f) +
      teichmullerSection p K (PowerSeries.constantCoeff f) = 0 := by
    have h := congrArg (cohenEval p K hϖ) hsplit
    rw [hf, map_add, map_mul, cohenEval_X, cohenEval_C] at h
    exact h.symm
  have h1 : ϖ * cohenEval p K hϖ (PowerSeries.mk fun i =>
        PowerSeries.coeff (i + 1) f) ∈ 𝓂[K] := by
    rw [maximalIdeal_eq_span_uniformizer K hϖ, Ideal.mem_span_singleton]
    exact ⟨_, rfl⟩
  have hmem : teichmullerSection p K (PowerSeries.constantCoeff f) ∈ 𝓂[K] := by
    have heq : teichmullerSection p K (PowerSeries.constantCoeff f) =
        -(ϖ * cohenEval p K hϖ (PowerSeries.mk fun i =>
          PowerSeries.coeff (i + 1) f)) := by
      linear_combination heval
    rw [heq]
    exact (𝓂[K]).neg_mem h1
  have hres := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  rw [teichmullerSection_residue] at hres
  exact hres

include p in
/-- The evaluation is injective: all coefficients of a series in the kernel
vanish, by successive constant-coefficient stripping. -/
theorem cohenEval_injective {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    Function.Injective (cohenEval p K hϖ) := by
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hcoeff : ∀ i : ℕ, ∀ f : PowerSeries 𝓀[K], cohenEval p K hϖ f = 0 →
      PowerSeries.coeff i f = 0 := by
    intro i
    induction i with
    | zero =>
        intro f hf
        have h := cohenEval_constantCoeff_eq_zero p K hϖ hf
        rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ i ih =>
        intro f hf
        have h0 := cohenEval_constantCoeff_eq_zero p K hϖ hf
        have hsplit := PowerSeries.eq_X_mul_shift_add_const f
        have heval : ϖ * cohenEval p K hϖ (PowerSeries.mk fun j =>
              PowerSeries.coeff (j + 1) f) = 0 := by
          have h := congrArg (cohenEval p K hϖ) hsplit
          rw [hf, map_add, map_mul, cohenEval_X, cohenEval_C, h0, map_zero,
            add_zero] at h
          exact h.symm
        have hshift : cohenEval p K hϖ (PowerSeries.mk fun j =>
              PowerSeries.coeff (j + 1) f) = 0 := by
          rcases mul_eq_zero.mp heval with h | h
          · exact absurd h hϖ0
          · exact h
        have hrec := ih (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) f) hshift
        rw [PowerSeries.coeff_mk] at hrec
        exact hrec
  intro f g hfg
  apply PowerSeries.ext
  intro i
  have hsub : cohenEval p K hϖ (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  have := hcoeff i (f - g) hsub
  rw [map_sub, sub_eq_zero] at this
  exact this

include p in
/-- The Cohen ring equivalence `𝓀[K]⟦X⟧ ≃+* 𝒪[K]`: evaluation at the
uniformizer with Teichmüller coefficients. -/
noncomputable def cohenRingEquiv {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    PowerSeries 𝓀[K] ≃+* ↥𝒪[K] :=
  RingEquiv.ofBijective (cohenEval p K hϖ)
    ⟨cohenEval_injective p K hϖ, cohenEval_surjective p K hϖ⟩

theorem cohenRingEquiv_apply {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : PowerSeries 𝓀[K]) :
    cohenRingEquiv p K hϖ f = cohenEval p K hϖ f := rfl

include p in
@[simp] theorem cohenRingEquiv_C {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) (c : 𝓀[K]) :
    cohenRingEquiv p K hϖ (PowerSeries.C c) = teichmullerSection p K c :=
  cohenEval_C p K hϖ c

include p in
@[simp] theorem cohenRingEquiv_X {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    cohenRingEquiv p K hϖ PowerSeries.X = ϖ :=
  cohenEval_X p K hϖ

end
end NT0349Teichmuller


end NT0349Inline_NT0349CohenIso


/-! ===== inlined from `NT0349CohenField.lean` ===== -/

section NT0349Inline_NT0349CohenField

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # NT0349: the field-level Cohen equivalence and filtration transport

The ring equivalence `cohenRingEquiv : 𝓀[K]⟦X⟧ ≃+* 𝒪[K]` of
`NT0349CohenIso.lean` extends to the fraction fields, giving the actual
field identification `𝓀[K]⸨X⸩ ≃+* K` of a char-`p` nonarchimedean local
field with the Laurent-series model.  The formal uniformizer
`X = HahnSeries.single 1 1` maps to the chosen uniformizer `ϖ`, and the
`X`-adic filtration maps onto the maximal-ideal-adic filtration; both
directions of the principal-unit transport are proved. -/

namespace NT0349Teichmuller

open scoped ValuativeRel LaurentSeries PowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The fraction-ring instance on the valuation integers of `K`. -/
private instance : IsFractionRing ↥𝒪[K] K :=
  ValuationRing.instIsFractionRingInteger (ValuativeRel.valuation K)

include p in
/-- The field-level Cohen equivalence `𝓀[K]⸨X⸩ ≃+* K`: Laurent series over
the residue field evaluated at the uniformizer with Teichmüller
coefficients. -/
noncomputable def cohenFieldEquiv {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    𝓀[K]⸨X⸩ ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (cohenRingEquiv p K hϖ)

include p in
/-- The field equivalence extends the ring equivalence on power series. -/
theorem cohenFieldEquiv_algebraMap {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (f : 𝓀[K]⟦X⟧) :
    cohenFieldEquiv p K hϖ (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ f) =
      algebraMap ↥𝒪[K] K (cohenRingEquiv p K hϖ f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

/-- The algebra map from the valuation integers to the field is the
coercion. -/
theorem algebraMap_integer_coe (x : ↥𝒪[K]) :
    algebraMap ↥𝒪[K] K x = (x : K) := rfl

/-- The coercion of a unit transported along a ring equivalence. -/
theorem unitsMapEquiv_coe {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : Rˣ) :
    ((Units.mapEquiv e.toMulEquiv x : Sˣ) : S) = e x := rfl

include p in
/-- The formal uniformizer `X` maps to the chosen uniformizer. -/
@[simp] theorem cohenFieldEquiv_X {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    cohenFieldEquiv p K hϖ (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ PowerSeries.X) =
      (ϖ : K) := by
  rw [cohenFieldEquiv_algebraMap, cohenRingEquiv_X]
  rfl

include p in
/-- The Hahn-series uniformizer `single 1 1` maps to the chosen
uniformizer. -/
theorem cohenFieldEquiv_single_one {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ) :
    cohenFieldEquiv p K hϖ (HahnSeries.single 1 (1 : 𝓀[K])) = (ϖ : K) := by
  have hX : (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ PowerSeries.X : 𝓀[K]⸨X⸩) =
      HahnSeries.single 1 (1 : 𝓀[K]) := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
  rw [← hX]
  exact cohenFieldEquiv_X p K hϖ

include p in
/-- Teichmüller constants are preserved. -/
@[simp] theorem cohenFieldEquiv_C {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (c : 𝓀[K]) :
    cohenFieldEquiv p K hϖ (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ (PowerSeries.C c)) =
      (teichmullerSection p K c : K) := by
  rw [cohenFieldEquiv_algebraMap, cohenRingEquiv_C]
  rfl

include p in
/-- The `X`-adic filtration maps into the maximal-ideal filtration. -/
theorem cohenRingEquiv_X_pow_mul_mem {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (m : ℕ) (g : 𝓀[K]⟦X⟧) :
    cohenRingEquiv p K hϖ (PowerSeries.X ^ m * g) ∈ 𝓂[K] ^ m := by
  have h1 : cohenRingEquiv p K hϖ (PowerSeries.X ^ m * g) =
      ϖ ^ m * cohenRingEquiv p K hϖ g := by
    rw [map_mul, map_pow, cohenRingEquiv_X]
  rw [h1, maximalIdeal_pow_eq_span_uniformizer_pow K hϖ]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

include p in
/-- Every element of `1 + 𝓂[K]^m` is the Cohen image of some series
`1 + X^m * g`. -/
theorem exists_cohenRingEquiv_one_add {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (m : ℕ) (x : ↥𝒪[K]) (hx : x - 1 ∈ 𝓂[K] ^ m) :
    ∃ g : 𝓀[K]⟦X⟧, cohenRingEquiv p K hϖ (1 + PowerSeries.X ^ m * g) = x := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
    (maximalIdeal_pow_eq_span_uniformizer_pow K hϖ m ▸ hx)
  refine ⟨(cohenRingEquiv p K hϖ).symm y, ?_⟩
  have e1 : cohenRingEquiv p K hϖ
        (1 + PowerSeries.X ^ m * (cohenRingEquiv p K hϖ).symm y) =
      1 + ϖ ^ m * y := by
    rw [map_add, map_one, map_mul, map_pow, cohenRingEquiv_X,
      RingEquiv.apply_symm_apply]
  rw [e1, ← hy]
  ring

include p in
/-- A `1 + X^m` series with `0 < m` is a unit in the power-series ring
(its constant coefficient is `1`). -/
theorem isUnit_one_add_X_pow_mul (m : ℕ) (hm : 0 < m) (g : 𝓀[K]⟦X⟧) :
    IsUnit (1 + PowerSeries.X ^ m * g : 𝓀[K]⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hz : PowerSeries.constantCoeff (PowerSeries.X ^ m * g : 𝓀[K]⟦X⟧) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.ne_zero_of_lt hm), zero_mul]
  rw [map_add, map_one, hz, add_zero]
  exact isUnit_one

include p in
/-- Filtration transport, forward direction: the Cohen image of a
`1 + X^m`-series unit is a principal unit of level `m`. -/
theorem cohenFieldEquiv_mem_principalUnits {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (m : ℕ) (hm : 0 < m) (g : 𝓀[K]⟦X⟧) (u : (𝓀[K]⸨X⸩)ˣ)
    (hu : (u : 𝓀[K]⸨X⸩) = algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ (1 + PowerSeries.X ^ m * g)) :
    Units.mapEquiv (cohenFieldEquiv p K hϖ).toMulEquiv u ∈
      (LocalFieldTheory.principalUnits K m).map
        (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K) := by
  obtain ⟨v, hv⟩ := isUnit_one_add_X_pow_mul (p := p) (K := K) m hm g
  have hvK : cohenRingEquiv p K hϖ (v : 𝓀[K]⟦X⟧) - 1 ∈ 𝓂[K] ^ m := by
    rw [hv, map_add, map_one, add_sub_cancel_left]
    exact cohenRingEquiv_X_pow_mul_mem p K hϖ m g
  let w : 𝒪[K]ˣ := Units.mapEquiv (cohenRingEquiv p K hϖ).toMulEquiv v
  have hwmem : w ∈ LocalFieldTheory.principalUnits K m := by
    have h : (w : 𝒪[K]) - 1 ∈ 𝓂[K] ^ m := by
      rw [unitsMapEquiv_coe]
      exact hvK
    exact h
  refine ⟨w, hwmem, ?_⟩
  apply Units.ext
  show ((LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K w : Kˣ) : K) =
    ((Units.mapEquiv (cohenFieldEquiv p K hϖ).toMulEquiv u : Kˣ) : K)
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_apply,
    unitsMapEquiv_coe, unitsMapEquiv_coe, hu, cohenFieldEquiv_algebraMap, ← hv]
  exact (algebraMap_integer_coe K _).symm

include p in
/-- Filtration transport, reverse direction: every principal unit of level
`m` in `K` is the Cohen image of a `1 + X^m`-series unit. -/
theorem mem_principalUnits_image_cohenFieldEquiv {ϖ : ↥𝒪[K]} (hϖ : Irreducible ϖ)
    (m : ℕ) (hm : 0 < m) (x : Kˣ)
    (hx : x ∈ (LocalFieldTheory.principalUnits K m).map
      (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K)) :
    ∃ u : (𝓀[K]⸨X⸩)ˣ, (∃ g : 𝓀[K]⟦X⟧,
        (u : 𝓀[K]⸨X⸩) = algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ (1 + PowerSeries.X ^ m * g)) ∧
      Units.mapEquiv (cohenFieldEquiv p K hϖ).toMulEquiv u = x := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hv' : ((v : 𝒪[K]) - 1) ∈ (𝓂[K] ^ m : Ideal ↥𝒪[K]) := hv
  obtain ⟨g, hg⟩ := exists_cohenRingEquiv_one_add p K hϖ m (v : 𝒪[K]) hv'
  obtain ⟨w, hw⟩ := isUnit_one_add_X_pow_mul (p := p) (K := K) m hm g
  have hunit : IsUnit (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ (1 + PowerSeries.X ^ m * g)) := by
    rw [← hw]
    exact (Units.isUnit w).map (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨u, ⟨g, hu⟩, ?_⟩
  apply Units.ext
  show ((Units.mapEquiv (cohenFieldEquiv p K hϖ).toMulEquiv u : Kˣ) : K) =
    ((LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K v : Kˣ) : K)
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_apply,
    unitsMapEquiv_coe, hu, cohenFieldEquiv_algebraMap, hg]
  exact algebraMap_integer_coe K _

end
end NT0349Teichmuller


end NT0349Inline_NT0349CohenField


/-! ===== inlined from `NT0349CompletedThetaPrimitive.lean` ===== -/

section NT0349Inline_NT0349CompletedThetaPrimitive

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Adapted from ClassFieldTheory/LubinTate/EqualCharacteristic/CompletedLevel/
CompletedPrimitiveAction.lean, theorem
equalCharacteristicCompletedAmbientBracket_mem_adjoin.
-/

namespace NT0349CompletedBracketAdjoin

noncomputable section

variable {k A E : Type*} [Field k] [Field A] [Field E]
  [Algebra A E]

/-- The equal characteristic Lubin–Tate polynomial iterate in the
completed level field. -/
def piIterate (q : ℕ) (t : E) : ℕ → E → E
  | 0, x => x
  | n + 1, x => (piIterate q t n x) ^ q + t * piIterate q t n x

/-- The finite bracket of a power series on a level point. -/
def bracket (q : ℕ) (ι : k →+* E) (t : E)
    (m : ℕ) (a : PowerSeries k) (x : E) : E :=
  ∑ i ∈ Finset.range m, ι (PowerSeries.coeff i a) * piIterate q t i x

/-- The distinguished polynomial iterate over the completed coefficient
field, written in the ambient field before base change. -/
def piPolynomialIterate (q : ℕ) (t : E) : ℕ → Polynomial E
  | 0 => Polynomial.X
  | n + 1 =>
      (piPolynomialIterate q t n) ^ q +
        Polynomial.C t * piPolynomialIterate q t n

/-- The primitive level polynomial associated to the distinguished
endomorphism. -/
def primitivePolynomial (q : ℕ) (t : E) (n : ℕ) : Polynomial E :=
  (piPolynomialIterate q t n) ^ (q - 1) + Polynomial.C t

@[simp] theorem eval_piPolynomialIterate (q : ℕ) (t : E)
    (n : ℕ) (x : E) :
    (piPolynomialIterate q t n).eval x = piIterate q t n x := by
  induction n with
  | zero => simp [piPolynomialIterate, piIterate]
  | succ n ih =>
      simp [piPolynomialIterate, piIterate, ih]

theorem eval_primitivePolynomial (q : ℕ) (t : E)
    (n : ℕ) (x : E) :
    (primitivePolynomial q t n).eval x =
      (piIterate q t n x) ^ (q - 1) + t := by
  simp [primitivePolynomial]

/-- The distinguished iterate has the expected leading degree. -/
theorem piPolynomialIterate_monic_natDegree
    (q : ℕ) (hq : 1 < q) (t : E) (n : ℕ) :
    (piPolynomialIterate q t n).Monic ∧
      (piPolynomialIterate q t n).natDegree = q ^ n := by
  induction n with
  | zero =>
      simp [piPolynomialIterate]
  | succ n ih =>
      obtain ⟨hmonic, hdegree⟩ := ih
      let P := piPolynomialIterate q t n
      have hpos : 0 < P.natDegree := by
        rw [hdegree]
        exact pow_pos (by omega) _
      have hlt : (Polynomial.C t * P).natDegree < (P ^ q).natDegree := by
        rw [Polynomial.natDegree_pow, hdegree]
        have hle : (Polynomial.C t * P).natDegree ≤ P.natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        rw [hdegree] at hle
        exact lt_of_le_of_lt hle (by
          have hq : 1 < q := hq
          nlinarith [pow_pos (by omega : 0 < q) n])
      have hdeg : (P ^ q).natDegree = q ^ (n + 1) := by
        rw [Polynomial.natDegree_pow, hdegree, pow_succ]
        exact Nat.mul_comm _ _
      have hmonicpow : (P ^ q).Monic := hmonic.pow _
      have hmonic' : ((P ^ q) + Polynomial.C t * P).Monic :=
        hmonicpow.add_of_left (Polynomial.degree_lt_degree hlt)
      constructor
      · simpa [piPolynomialIterate, P] using hmonic'
      · change ((P ^ q) + Polynomial.C t * P).natDegree = _
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg]

/-- The primitive polynomial has degree `(q-1)q^n` and is monic. -/
theorem primitivePolynomial_monic_natDegree
    (q : ℕ) (hq : 1 < q) (t : E) (n : ℕ) :
    (primitivePolynomial q t n).Monic ∧
      (primitivePolynomial q t n).natDegree =
        (q - 1) * q ^ n := by
  obtain ⟨hP, hd⟩ := piPolynomialIterate_monic_natDegree q hq t n
  let P := piPolynomialIterate q t n
  have hpow : (P ^ (q - 1)).Monic := hP.pow _
  have hpos : 0 < (q - 1) * q ^ n :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq) (pow_pos (by omega) _)
  have hdegpow : (P ^ (q - 1)).natDegree =
      (q - 1) * q ^ n := by
    rw [Polynomial.natDegree_pow, hd]
  have hlt : (Polynomial.C t).natDegree <
      (P ^ (q - 1)).natDegree := by
    rw [Polynomial.natDegree_C, hdegpow]
    exact hpos
  have hmonic : (P ^ (q - 1) + Polynomial.C t).Monic :=
    hpow.add_of_left (Polynomial.degree_lt_degree hlt)
  constructor
  · simpa [primitivePolynomial, P] using hmonic
  · change (P ^ (q - 1) + Polynomial.C t).natDegree = _
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdegpow]

/-- Each iterate commutes with multiplication by a coefficient from the
finite residue field. -/
theorem piIterate_coefficient_mul [Finite k]
    (ι : k →+* E) (t : E) (i : ℕ) (c : k) (x : E) :
    piIterate (Nat.card k) t i (ι c * x) =
      ι c * piIterate (Nat.card k) t i x := by
  letI : Fintype k := Fintype.ofFinite k
  have hc : c ^ Nat.card k = c := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card c
  induction i with
  | zero => rfl
  | succ i ih =>
      change (piIterate (Nat.card k) t i (ι c * x)) ^ Nat.card k +
          t * piIterate (Nat.card k) t i (ι c * x) = _
      rw [ih, mul_pow, ← map_pow, hc]
      change ι c * (piIterate (Nat.card k) t i x) ^ Nat.card k +
        t * (ι c * piIterate (Nat.card k) t i x) =
        ι c * ((piIterate (Nat.card k) t i x) ^ Nat.card k +
          t * piIterate (Nat.card k) t i x)
      ring

/-- Each iterate is additive in characteristic matching the residue field. -/
theorem piIterate_add [Finite k] [CharP E (ringChar k)]
    (t : E) (i : ℕ) (x y : E) :
    piIterate (Nat.card k) t i (x + y) =
      piIterate (Nat.card k) t i x + piIterate (Nat.card k) t i y := by
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  have hchar : CharP E p := by
    rwa [← ringChar.eq k p]
  have hpow (a b : E) : (a + b) ^ Nat.card k = a ^ Nat.card k + b ^ Nat.card k := by
    obtain ⟨⟨n, hn⟩, ⟨hpprime, hcard⟩⟩ := FiniteField.card k p
    letI : Fact p.Prime := ⟨hpprime⟩
    rw [show Nat.card k = p ^ n by simpa only [Nat.card_eq_fintype_card] using hcard]
    exact add_pow_char_pow a b p n
  induction i with
  | zero => rfl
  | succ i ih =>
      change (piIterate (Nat.card k) t i (x + y)) ^ Nat.card k +
          t * piIterate (Nat.card k) t i (x + y) = _
      rw [ih, hpow, mul_add]
      change _ = (piIterate (Nat.card k) t i x ^ Nat.card k +
        t * piIterate (Nat.card k) t i x) +
        (piIterate (Nat.card k) t i y ^ Nat.card k +
        t * piIterate (Nat.card k) t i y)
      ring

/-- Iterates compose according to addition of exponents. -/
theorem piIterate_add_index (q : ℕ) (t : E) (i j : ℕ) (x : E) :
    piIterate q t (i + j) x = piIterate q t i (piIterate q t j x) := by
  induction i with
  | zero => simp [piIterate]
  | succ i ih =>
      rw [Nat.succ_add]
      rw [piIterate, ih]
      rfl

theorem piIterate_zero (q : ℕ) (hq : q ≠ 0) (t : E) (j : ℕ) :
    piIterate q t j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change (piIterate q t j 0) ^ q + t * piIterate q t j 0 = 0
      simp [ih, hq]

/-- Iterates distribute across a finite sum in equal characteristic. -/
theorem piIterate_sum [Finite k] [CharP E (ringChar k)]
    (t : E) (j : ℕ) {I : Type*} (s : Finset I) (f : I → E) :
    piIterate (Nat.card k) t j (∑ i ∈ s, f i) =
      ∑ i ∈ s, piIterate (Nat.card k) t j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [piIterate_zero (Nat.card k) Nat.card_pos.ne' t j]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, piIterate_add, ih]

/-- Iterates commute with every finite bracket. -/
theorem piIterate_bracket [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m j : ℕ)
    (a : PowerSeries k) (x : E) :
    piIterate (Nat.card k) t j
      (bracket (Nat.card k) ι t m a x) =
      bracket (Nat.card k) ι t m a
        (piIterate (Nat.card k) t j x) := by
  unfold bracket
  rw [piIterate_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [piIterate_coefficient_mul,
    ← piIterate_add_index, Nat.add_comm,
    piIterate_add_index]

/-- Adding one truncation term does not change a bracket on torsion. -/
theorem bracket_succ_eq_of_torsion [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t m x = 0) :
    bracket (Nat.card k) ι t (m + 1) a x =
      bracket (Nat.card k) ι t m a x := by
  unfold bracket
  rw [Finset.sum_range_succ, hx, mul_zero, add_zero]

/-- A bracket of level-`m` torsion is itself level-`m` torsion. -/
theorem bracket_torsion [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t m x = 0) :
    piIterate (Nat.card k) t m
      (bracket (Nat.card k) ι t m a x) = 0 := by
  rw [piIterate_bracket, hx,
    show bracket (Nat.card k) ι t m a (0 : E) = 0 by
      unfold bracket
      simp [piIterate_zero (Nat.card k) Nat.card_pos.ne' t]]

/-- The first distinguished iterate of an `m+1` bracket is the
`m` bracket of the distinguished iterate on torsion. -/
theorem piIterate_one_bracket_succ_of_torsion
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t (m + 1) x = 0) :
    piIterate (Nat.card k) t 1
      (bracket (Nat.card k) ι t (m + 1) a x) =
      bracket (Nat.card k) ι t m a
        (piIterate (Nat.card k) t 1 x) := by
  rw [piIterate_bracket]
  apply bracket_succ_eq_of_torsion
  change piIterate (Nat.card k) t m
      (piIterate (Nat.card k) t 1 x) = 0
  rw [← piIterate_add_index, Nat.add_comm]
  simpa [Nat.add_comm] using hx

/-- A bracket splits into its constant term and the tail bracket
evaluated at the first distinguished iterate. -/
theorem bracket_succ_apply [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E) :
    bracket (Nat.card k) ι t (m + 1) a x =
      ι (PowerSeries.coeff 0 a) * x +
        bracket (Nat.card k) ι t m
          (PowerSeries.mk fun i => PowerSeries.coeff (i + 1) a)
          (piIterate (Nat.card k) t 1 x) := by
  unfold bracket
  rw [Finset.sum_range_succ']
  rw [add_comm]
  simp only [PowerSeries.coeff_mk]
  change ι (PowerSeries.coeff 0 a) * x +
    (∑ i ∈ Finset.range m,
      ι (PowerSeries.coeff (i + 1) a) *
        piIterate (Nat.card k) t (i + 1) x) =
    ι (PowerSeries.coeff 0 a) * x +
      (∑ i ∈ Finset.range m,
        ι (PowerSeries.coeff (i + 1) a) *
          piIterate (Nat.card k) t i
            (piIterate (Nat.card k) t 1 x))
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact piIterate_add_index (Nat.card k) t i 1 x

private def seriesTail (a : PowerSeries k) : PowerSeries k :=
  PowerSeries.mk fun i => PowerSeries.coeff (i + 1) a

private theorem seriesTail_coeff (a : PowerSeries k) (i : ℕ) :
    PowerSeries.coeff i (seriesTail a) = PowerSeries.coeff (i + 1) a := by
  simp [seriesTail]

private theorem series_eq_X_mul_tail_add_C (a : PowerSeries k) :
    a = PowerSeries.X * seriesTail a +
      PowerSeries.C (PowerSeries.coeff 0 a) := by
  simpa [seriesTail, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    PowerSeries.eq_X_mul_shift_add_const a

private theorem seriesTail_mul (a b : PowerSeries k) :
    seriesTail (a * b) =
      PowerSeries.C (PowerSeries.coeff 0 a) * seriesTail b +
        seriesTail a * b := by
  apply PowerSeries.X_mul_injective
  have ha := series_eq_X_mul_tail_add_C a
  have hb := series_eq_X_mul_tail_add_C b
  have hab := series_eq_X_mul_tail_add_C (a * b)
  have hcoeff :
      PowerSeries.coeff 0 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  calc
    PowerSeries.X * seriesTail (a * b) =
        a * b - PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by
      calc
        _ =
            (PowerSeries.X * seriesTail (a * b) +
                PowerSeries.C (PowerSeries.coeff 0 (a * b))) -
              PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by ring
        _ = a * b - PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by
          rw [← hab]
    _ = a * b - PowerSeries.C
          (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
      rw [hcoeff]
    _ =
        (PowerSeries.X * seriesTail a +
            PowerSeries.C (PowerSeries.coeff 0 a)) * b -
          PowerSeries.C
            (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
      exact congrArg
        (fun z : PowerSeries k ↦
          z * b - PowerSeries.C
            (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) ha
    _ = PowerSeries.X * (seriesTail a * b) +
          (PowerSeries.C (PowerSeries.coeff 0 a) * b -
            PowerSeries.C
              (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) := by
      ring

    _ = PowerSeries.X * (seriesTail a * b) +
          PowerSeries.X *
            (PowerSeries.C (PowerSeries.coeff 0 a) *
              seriesTail b) := by
      congr 1
      calc
        PowerSeries.C (PowerSeries.coeff 0 a) * b -
            PowerSeries.C
              (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) =
            PowerSeries.C (PowerSeries.coeff 0 a) *
                (PowerSeries.X * seriesTail b +
                  PowerSeries.C (PowerSeries.coeff 0 b)) -
              PowerSeries.C
                (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
          exact congrArg
            (fun z : PowerSeries k ↦
              PowerSeries.C (PowerSeries.coeff 0 a) * z -
                PowerSeries.C
                  (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) hb
        _ = PowerSeries.X *
            (PowerSeries.C (PowerSeries.coeff 0 a) *
              seriesTail b) := by
          rw [mul_add,
            ← map_mul (PowerSeries.C : k →+* PowerSeries k)]
          ring
    _ = PowerSeries.X *
          (PowerSeries.C (PowerSeries.coeff 0 a) *
              seriesTail b +
            seriesTail a * b) := by
      ring

private theorem bracket_add_series [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a b : PowerSeries k) (x : E) :
    bracket (Nat.card k) ι t m (a + b) x =
      bracket (Nat.card k) ι t m a x +
        bracket (Nat.card k) ι t m b x := by
  simp only [bracket, map_add, add_mul, Finset.sum_add_distrib]

private theorem bracket_sub_series [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a b : PowerSeries k) (x : E) :
    bracket (Nat.card k) ι t m (a - b) x =
      bracket (Nat.card k) ι t m a x -
        bracket (Nat.card k) ι t m b x := by
  simp only [bracket, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem bracket_C_mul [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (c : k) (a : PowerSeries k) (x : E) :
    bracket (Nat.card k) ι t m (PowerSeries.C c * a) x =
      ι c * bracket (Nat.card k) ι t m a x := by
  unfold bracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_C_mul, map_mul]
  ring

/-- Multiplication of finite Lubin–Tate brackets on actual torsion points. -/
theorem bracket_mul_of_torsion [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a b : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t m x = 0) :
    bracket (Nat.card k) ι t m (a * b) x =
      bracket (Nat.card k) ι t m a
        (bracket (Nat.card k) ι t m b x) := by
  induction m generalizing a b x with
  | zero =>
      simp [bracket]
  | succ m ih =>
      have hxpred : piIterate (Nat.card k) t m
          (piIterate (Nat.card k) t 1 x) = 0 := by
        rw [← piIterate_add_index]
        simpa [Nat.add_comm] using hx
      have hcoeff :
          PowerSeries.coeff 0 (a * b) =
            PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      calc
        bracket (Nat.card k) ι t (m + 1) (a * b) x =
            ι (PowerSeries.coeff 0 (a * b)) * x +
              bracket (Nat.card k) ι t m
                (seriesTail (a * b))
                (piIterate (Nat.card k) t 1 x) := by
          simpa [seriesTail] using bracket_succ_apply ι t m (a * b) x
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              bracket (Nat.card k) ι t m
                (PowerSeries.C (PowerSeries.coeff 0 a) *
                    seriesTail b + seriesTail a * b)
                (piIterate (Nat.card k) t 1 x) := by
          rw [hcoeff, seriesTail_mul]
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (bracket (Nat.card k) ι t m
                  (PowerSeries.C (PowerSeries.coeff 0 a) * seriesTail b)
                  (piIterate (Nat.card k) t 1 x) +
                bracket (Nat.card k) ι t m
                  (seriesTail a * b)
                  (piIterate (Nat.card k) t 1 x)) := by
          rw [bracket_add_series]
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (ι (PowerSeries.coeff 0 a) *
                  bracket (Nat.card k) ι t m (seriesTail b)
                    (piIterate (Nat.card k) t 1 x) +
                bracket (Nat.card k) ι t m (seriesTail a)
                  (bracket (Nat.card k) ι t m b
                    (piIterate (Nat.card k) t 1 x))) := by
          rw [bracket_C_mul, ih (seriesTail a) b
            (piIterate (Nat.card k) t 1 x) hxpred]
        _ =
            ι (PowerSeries.coeff 0 a) *
              (ι (PowerSeries.coeff 0 b) * x +
                bracket (Nat.card k) ι t m (seriesTail b)
                  (piIterate (Nat.card k) t 1 x)) +
              bracket (Nat.card k) ι t m (seriesTail a)
                (bracket (Nat.card k) ι t m b
                  (piIterate (Nat.card k) t 1 x)) := by
          rw [map_mul]
          ring
        _ =
            ι (PowerSeries.coeff 0 a) *
              bracket (Nat.card k) ι t (m + 1) b x +
              bracket (Nat.card k) ι t m (seriesTail a)
                (piIterate (Nat.card k) t 1
                  (bracket (Nat.card k) ι t (m + 1) b x)) := by
          rw [piIterate_one_bracket_succ_of_torsion ι t m b x hx]
          rw [show bracket (Nat.card k) ι t (m + 1) b x =
            ι (PowerSeries.coeff 0 b) * x +
              bracket (Nat.card k) ι t m (seriesTail b)
                (piIterate (Nat.card k) t 1 x) by
              simpa [seriesTail] using bracket_succ_apply ι t m b x]
        _ = bracket (Nat.card k) ι t (m + 1) a
              (bracket (Nat.card k) ι t (m + 1) b x) := by
          simpa [seriesTail] using
            (bracket_succ_apply ι t m a
              (bracket (Nat.card k) ι t (m + 1) b x)).symm

/-- On an input killed by the level iterate, higher iterates vanish. -/
theorem piIterate_eq_zero_of_le
    (q : ℕ) (hq : q ≠ 0) (t : E) {n m : ℕ} (hnm : n ≤ m) (x : E)
    (hx : piIterate q t n x = 0) : piIterate q t m x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using hx
  | succ d ih =>
      change (piIterate q t (n + d) x) ^ q +
          t * piIterate q t (n + d) x = 0
      rw [ih (Nat.le_add_right n d)]
      simp [hq]

/-- Bracket evaluation is additive in its input. -/
theorem bracket_add [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x y : E) :
    bracket (Nat.card k) ι t m a (x + y) =
      bracket (Nat.card k) ι t m a x +
        bracket (Nat.card k) ι t m a y := by
  simp only [bracket, piIterate_add, mul_add, Finset.sum_add_distrib]


/-- A constant power series acts by its residue scalar. -/
theorem bracket_C [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ) (c : k) (x : E) :
    bracket (Nat.card k) ι t (m + 1) (PowerSeries.C c) x = ι c * x := by
  unfold bracket
  rw [Finset.sum_eq_single 0]
  · simp [piIterate]
  · intro i hi hi0
    simp [PowerSeries.coeff_C, hi0]
  · simp

/-- A bracket on a level-one torsion point depends only on its constant
coefficient. -/
theorem bracket_level_one [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t 1 x = 0) :
    bracket (Nat.card k) ι t (m + 1) a x =
      ι (PowerSeries.coeff 0 a) * x := by
  induction m with
  | zero =>
      unfold bracket
      simp [piIterate]
  | succ m ih =>
      have hxm : piIterate (Nat.card k) t (m + 1) x = 0 :=
        piIterate_eq_zero_of_le (Nat.card k) Nat.card_pos.ne' t
          (Nat.succ_le_succ (Nat.zero_le m)) x hx
      rw [show m.succ + 1 = (m + 1) + 1 by omega,
        bracket_succ_eq_of_torsion ι t (m + 1) a x hxm, ih]

/-- A unit bracket scales the predecessor of a primitive torsion point
by its constant coefficient. -/
theorem piIterate_bracket_of_torsion [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : PowerSeries k) (x : E)
    (hx : piIterate (Nat.card k) t (m + 1) x = 0) :
    piIterate (Nat.card k) t m
      (bracket (Nat.card k) ι t (m + 1) a x) =
      ι (PowerSeries.coeff 0 a) *
        piIterate (Nat.card k) t m x := by
  rw [piIterate_bracket]
  apply bracket_level_one ι t m a
  change piIterate (Nat.card k) t 1
      (piIterate (Nat.card k) t m x) = 0
  rw [← piIterate_add_index]
  simpa [Nat.add_comm] using hx

/-- The primitive equation survives every unit bracket. -/
theorem primitive_equation_unit_bracket
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : (PowerSeries k)ˣ) (x : E)
    (hx : piIterate (Nat.card k) t (m + 1) x = 0)
    (heq : (piIterate (Nat.card k) t m x) ^ (Nat.card k - 1) + t = 0) :
    (piIterate (Nat.card k) t m
      (bracket (Nat.card k) ι t (m + 1) (a : PowerSeries k) x)) ^
        (Nat.card k - 1) + t = 0 := by
  have hc : PowerSeries.coeff 0 (a : PowerSeries k) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp a.isUnit).ne_zero
  have hcpow :
      (PowerSeries.coeff 0 (a : PowerSeries k)) ^ (Nat.card k - 1) = 1 := by
    letI : Fintype k := Fintype.ofFinite k
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.pow_card_sub_one_eq_one _ hc
  rw [piIterate_bracket_of_torsion ι t m (a : PowerSeries k) x hx,
    mul_pow, ← map_pow, hcpow, map_one, one_mul]
  exact heq

/-- Every unit bracket of a primitive torsion point is an actual root
of the primitive division polynomial. -/
theorem primitivePolynomial_isRoot_bracket
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (m : ℕ)
    (a : (PowerSeries k)ˣ) (x : E)
    (hx : piIterate (Nat.card k) t (m + 1) x = 0)
    (heq : (piIterate (Nat.card k) t m x) ^ (Nat.card k - 1) + t = 0) :
    (primitivePolynomial (Nat.card k) t m).IsRoot
      (bracket (Nat.card k) ι t (m + 1) (a : PowerSeries k) x) := by
  rw [Polynomial.IsRoot, eval_primitivePolynomial]
  exact primitive_equation_unit_bracket ι t m a x hx heq

/-- Faithfulness of finite brackets on a primitive point: equality of
images determines every coefficient visible at that level. -/
theorem primitive_bracket_eq_coeff
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (n : ℕ) (x : E)
    (hx : piIterate (Nat.card k) t (n + 1) x = 0)
    (hxpred : piIterate (Nat.card k) t n x ≠ 0)
    (a b : PowerSeries k)
    (hbracket : bracket (Nat.card k) ι t (n + 1) a x =
      bracket (Nat.card k) ι t (n + 1) b x) :
    ∀ i ≤ n, PowerSeries.coeff i a = PowerSeries.coeff i b := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
      let d := a - b
      have hdx : bracket (Nat.card k) ι t (n + 1) d x = 0 := by
        change bracket (Nat.card k) ι t (n + 1) (a - b) x = 0
        rw [bracket_sub_series]
        exact sub_eq_zero.mpr hbracket
      have hshift :
          bracket (Nat.card k) ι t (n + 1) d
            (piIterate (Nat.card k) t (n - i) x) = 0 := by
        rw [← piIterate_bracket]
        rw [hdx, piIterate_zero (Nat.card k) Nat.card_pos.ne']
      rw [bracket] at hshift
      have hsum :
          (∑ j ∈ Finset.range (n + 1),
              ι (PowerSeries.coeff j d) *
                piIterate (Nat.card k) t j
                  (piIterate (Nat.card k) t (n - i) x)) =
            ι (PowerSeries.coeff i d) *
              piIterate (Nat.card k) t n x := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [← piIterate_add_index, Nat.add_sub_of_le hi]
        · intro j hj hji
          by_cases hji' : j < i
          · have hcoeff : PowerSeries.coeff j d = 0 := by
              change PowerSeries.coeff j (a - b) = 0
              rw [map_sub, ih j hji' (by omega), sub_self]
            rw [hcoeff, map_zero, zero_mul]
          · have hij : i < j := lt_of_le_of_ne (Nat.le_of_not_gt hji')
              (Ne.symm hji)
            have hkill :
                piIterate (Nat.card k) t j
                  (piIterate (Nat.card k) t (n - i) x) = 0 := by
              rw [← piIterate_add_index]
              exact piIterate_eq_zero_of_le (Nat.card k)
                Nat.card_pos.ne' t (n := n + 1)
                (m := j + (n - i)) (by omega) x hx
            rw [hkill, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr
            (Nat.lt_succ_iff.mpr hi))).elim
      rw [hsum] at hshift
      have hcoeffMap : ι (PowerSeries.coeff i d) = 0 :=
        (mul_eq_zero.mp hshift).resolve_right hxpred
      have hcoeff : PowerSeries.coeff i d = 0 := by
        apply ι.injective
        simpa using hcoeffMap
      simpa [d, sub_eq_zero] using hcoeff

/-- Visible coefficients of an actual power-series unit. -/
structure UnitParameter (k : Type*) [Field k] (n : ℕ) where
  constantUnit : kˣ
  higherCoeff : Fin n → k

instance unitParameterFinite [Finite k] (n : ℕ) :
    Finite (UnitParameter k n) := by
  let e : UnitParameter k n ≃ kˣ × (Fin n → k) := {
    toFun a := (a.constantUnit, a.higherCoeff)
    invFun a := ⟨a.1, a.2⟩
    left_inv a := by cases a; rfl
    right_inv a := rfl }
  exact Finite.of_equiv _ e.symm

private def unitParameterSeries (n : ℕ)
    (a : UnitParameter k n) : PowerSeries k :=
  PowerSeries.mk fun i =>
    if i = 0 then (a.constantUnit : k)
    else if hi : i - 1 < n then a.higherCoeff ⟨i - 1, hi⟩ else 0

@[simp] private theorem unitParameterSeries_coeff_zero (n : ℕ)
    (a : UnitParameter k n) :
    PowerSeries.coeff 0 (unitParameterSeries n a) =
      (a.constantUnit : k) := by
  simp [unitParameterSeries]

@[simp] private theorem unitParameterSeries_coeff_succ (n : ℕ)
    (a : UnitParameter k n) (i : Fin n) :
    PowerSeries.coeff (i + 1) (unitParameterSeries n a) =
      a.higherCoeff i := by
  simp [unitParameterSeries, i.isLt]

private theorem unitParameterSeries_isUnit (n : ℕ)
    (a : UnitParameter k n) :
    IsUnit (unitParameterSeries n a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    unitParameterSeries_coeff_zero]
  exact a.constantUnit.isUnit

/-- The genuine power-series unit represented by a visible parameter. -/
def unitParameterUnit (n : ℕ)
    (a : UnitParameter k n) : (PowerSeries k)ˣ :=
  (unitParameterSeries_isUnit n a).unit

@[simp] theorem unitParameterUnit_val (n : ℕ)
    (a : UnitParameter k n) :
    (unitParameterUnit n a : PowerSeries k) =
      unitParameterSeries n a :=
  (unitParameterSeries_isUnit n a).unit_spec

/-- Equality of all visible coefficients determines the parameter. -/
theorem unitParameter_eq_of_coeff_eq (n : ℕ)
    (a b : UnitParameter k n)
    (hcoeff : ∀ i ≤ n,
      PowerSeries.coeff i (unitParameterSeries n a) =
        PowerSeries.coeff i (unitParameterSeries n b)) :
    a = b := by
  cases a with
  | mk ac ah =>
    cases b with
    | mk bc bh =>
      have hc : ac = bc := by
        apply Units.ext
        simpa using hcoeff 0 (Nat.zero_le n)
      subst bc
      have hh : ah = bh := by
        funext i
        simpa using hcoeff (i + 1) (Nat.succ_le_iff.mpr i.isLt)
      subst bh
      rfl

/-- The parameter space has the degree expected of the primitive
Lubin–Tate polynomial. -/
theorem unitParameter_natCard [Finite k] (n : ℕ) :
    Nat.card (UnitParameter k n) =
      (Nat.card k - 1) * Nat.card k ^ n := by
  have e : UnitParameter k n ≃ kˣ × (Fin n → k) := {
    toFun a := (a.constantUnit, a.higherCoeff)
    invFun a := ⟨a.1, a.2⟩
    left_inv a := by cases a; rfl
    right_inv a := rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_units,
    Nat.card_fun, Nat.card_fin]

/-- Distinct visible unit parameters give distinct bracket images of a
primitive level point. -/
theorem unitParameter_bracket_injective
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (n : ℕ) (x : E)
    (hx : piIterate (Nat.card k) t (n + 1) x = 0)
    (hxpred : piIterate (Nat.card k) t n x ≠ 0) :
    Function.Injective (fun a : UnitParameter k n =>
      bracket (Nat.card k) ι t (n + 1)
        (unitParameterSeries n a) x) := by
  intro a b hab
  apply unitParameter_eq_of_coeff_eq n a b
  exact primitive_bracket_eq_coeff ι t n x hx hxpred
    (unitParameterSeries n a) (unitParameterSeries n b) hab

/-- The visible parameter family consists of genuine primitive roots. -/
theorem unitParameter_bracket_isRoot
    [Finite k] [CharP E (ringChar k)]
    (ι : k →+* E) (t : E) (n : ℕ) (x : E)
    (hx : piIterate (Nat.card k) t (n + 1) x = 0)
    (heq : (piIterate (Nat.card k) t n x) ^ (Nat.card k - 1) + t = 0)
    (a : UnitParameter k n) :
    (primitivePolynomial (Nat.card k) t n).IsRoot
      (bracket (Nat.card k) ι t (n + 1)
        (unitParameterSeries n a) x) := by
  simpa [unitParameterUnit_val] using
    primitivePolynomial_isRoot_bracket ι t n
      (unitParameterUnit n a) x hx heq

/-- A unit and its inverse act by mutually inverse brackets on torsion. -/
theorem bracket_unit_recover [Finite k]
    (ι : k →+* E) (t : E) (m : ℕ) (a : (PowerSeries k)ˣ) (x : E)
    [CharP E (ringChar k)]
    (hx : piIterate (Nat.card k) t (m + 1) x = 0) :
    bracket (Nat.card k) ι t (m + 1) (↑(a⁻¹))
      (bracket (Nat.card k) ι t (m + 1) a x) = x := by
  rw [← bracket_mul_of_torsion ι t (m + 1) _ _ x hx]
  have hmul : ((a⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) * (a : PowerSeries k) = 1 :=
    Units.inv_mul a
  rw [hmul]
  simpa using bracket_C ι t m (1 : k) x

/-- A finite Lubin–Tate bracket is a polynomial expression in its
input over the completed coefficient field. -/
theorem bracket_mem_adjoin (q : ℕ) (ι : k →+* E) (t : E)
    (m : ℕ) (a : PowerSeries k) (x : E)
    (ht : t ∈ Algebra.adjoin A ({x} : Set E))
    (hι : ∀ c : k, ι c ∈ Algebra.adjoin A ({x} : Set E)) :
    bracket q ι t m a x ∈ Algebra.adjoin A ({x} : Set E) := by
  let S : Subalgebra A E := Algebra.adjoin A ({x} : Set E)
  have hx : x ∈ S := Algebra.subset_adjoin (Set.mem_singleton x)
  have hiter (i : ℕ) : piIterate q t i x ∈ S := by
    induction i with
    | zero => exact hx
    | succ i ih =>
        change (piIterate q t i x) ^ q + t * piIterate q t i x ∈ S
        exact S.add_mem (S.pow_mem ih q) (S.mul_mem ht ih)
  unfold bracket
  exact Subalgebra.sum_mem _ fun i _ => S.mul_mem (hι _) (hiter i)

/-- The inverse unit bracket recovers the primitive point and hence
generates its simple completed level. -/
theorem unit_bracket_adjoin_eq_top
    (q : ℕ) (ι : k →+* E) (t : E) (m : ℕ)
    (a b : PowerSeries k) (x : E)
    (hx : Algebra.adjoin A ({x} : Set E) = ⊤)
    (hbase_t : t ∈ (algebraMap A E).range)
    (hbase_ι : ∀ c : k, ι c ∈ (algebraMap A E).range)
    (hrecover : bracket q ι t m b (bracket q ι t m a x) = x) :
    Algebra.adjoin A ({bracket q ι t m a x} : Set E) = ⊤ := by
  let y := bracket q ι t m a x
  let S : Subalgebra A E := Algebra.adjoin A ({y} : Set E)
  have ht : t ∈ S := by
    obtain ⟨c, hc⟩ := hbase_t
    rw [← hc]
    exact S.algebraMap_mem c
  have hι : ∀ c : k, ι c ∈ S := by
    intro c
    obtain ⟨d, hd⟩ := hbase_ι c
    rw [← hd]
    exact S.algebraMap_mem d
  have hxS : x ∈ S := by
    rw [← hrecover]
    exact bracket_mem_adjoin q ι t m b y ht hι
  have hle : Algebra.adjoin A ({x} : Set E) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    simpa only [Set.mem_singleton_iff] using hz ▸ hxS
  rw [hx] at hle
  exact top_unique hle

end
end NT0349CompletedBracketAdjoin

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Root-family generation step adapted from recovered
ClassFieldTheory/LubinTate/EqualCharacteristic/CompletedLevel/CompletedPrimitiveAction.lean.
-/

namespace NT0349CompletedRootFamilyGeneration

noncomputable section

variable {A : Type*} [Field A]

/-- A full cardinality family of actual roots, each in the simple field of a
chosen primitive root, proves that root generates the completed splitting
field. -/
theorem primitive_root_generates_splitting_field
    (P : Polynomial A) (α : P.SplittingField)
    (T : Type*) [Finite T]
    (r : T → P.SplittingField)
    (hr : ∀ t, r t ∈ P.rootSet P.SplittingField)
    (hinj : Function.Injective r)
    (hcard : Nat.card T = Nat.card (P.rootSet P.SplittingField))
    (hmem : ∀ t, r t ∈ Algebra.adjoin A ({α} : Set P.SplittingField)) :
    Algebra.adjoin A ({α} : Set P.SplittingField) = ⊤ := by
  have hsurj : Function.Surjective (fun t : T =>
      (⟨r t, hr t⟩ : P.rootSet P.SplittingField)) := by
    exact ((Nat.bijective_iff_injective_and_card _).mpr (by
    constructor
    · intro t₁ t₂ h
      exact hinj (congrArg Subtype.val h)
    · exact hcard)).surjective
  have hall : (P.rootSet P.SplittingField : Set P.SplittingField) ⊆
      Algebra.adjoin A ({α} : Set P.SplittingField) := by
    intro y hy
    obtain ⟨t, ht⟩ := hsurj ⟨y, hy⟩
    have hty : r t = y := congrArg Subtype.val ht
    rw [← hty]
    exact hmem t
  have hle : Algebra.adjoin A (P.rootSet P.SplittingField :
      Set P.SplittingField) ≤
      Algebra.adjoin A ({α} : Set P.SplittingField) :=
    Algebra.adjoin_le hall
  rw [Polynomial.SplittingField.adjoin_rootSet] at hle
  exact top_unique hle

/-- A root family with as many distinct points as the polynomial degree
exhausts the roots in its splitting field. -/
theorem root_family_surjective_of_degree
    (P : Polynomial A) (T : Type*) [Finite T]
    (r : T → P.SplittingField)
    (hr : ∀ t, r t ∈ P.rootSet P.SplittingField)
    (hinj : Function.Injective r)
    (hcard : Nat.card T = P.natDegree) :
    Function.Surjective (fun t : T =>
      (⟨r t, hr t⟩ : P.rootSet P.SplittingField)) := by
  have hle : Nat.card (P.rootSet P.SplittingField) ≤
      P.natDegree := by
    simpa only [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
      Set.toFinset_card] using
      P.ncard_rootSet_le P.SplittingField
  have hle' : Nat.card T ≤
      Nat.card (P.rootSet P.SplittingField) :=
    Nat.card_le_card_of_injective (fun t : T =>
      (⟨r t, hr t⟩ : P.rootSet P.SplittingField)) (by
        intro x y h
        exact hinj (congrArg Subtype.val h))
  have heq : Nat.card T = Nat.card (P.rootSet P.SplittingField) :=
    le_antisymm hle' (by simpa [hcard] using hle)
  exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y h
    exact hinj (congrArg Subtype.val h), heq⟩).surjective

/-- Generation by one primitive root follows from a degree-sized bracket
family lying in its simple field. -/
theorem primitive_root_generates_of_degree
    (P : Polynomial A) (α : P.SplittingField)
    (T : Type*) [Finite T]
    (r : T → P.SplittingField)
    (hr : ∀ t, r t ∈ P.rootSet P.SplittingField)
    (hinj : Function.Injective r)
    (hcard : Nat.card T = P.natDegree)
    (hmem : ∀ t, r t ∈ Algebra.adjoin A ({α} : Set P.SplittingField)) :
    Algebra.adjoin A ({α} : Set P.SplittingField) = ⊤ := by
  have hsurj := root_family_surjective_of_degree P T r hr hinj hcard
  have hcard' : Nat.card T = Nat.card (P.rootSet P.SplittingField) := by
    apply Nat.card_eq_of_bijective _ ⟨?_, hsurj⟩
    intro x y h
    exact hinj (congrArg Subtype.val h)
  exact primitive_root_generates_splitting_field P α T r hr hinj hcard' hmem

end
end NT0349CompletedRootFamilyGeneration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Completed primitive root generation adapted from
ClassFieldTheory/LubinTate/EqualCharacteristic/CompletedLevel/CompletedPrimitiveAction.lean.
-/

-- The finite bracket arithmetic and root-family counting are compiled
-- separately in NT0349CompletedBracketAdjoin and
-- NT0349CompletedRootFamilyGeneration; final integration will inline them.

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Adapted from the recovered
ClassFieldTheory/LubinTate/EqualCharacteristic/Frobenius/LaurentSeriesFrobenius.lean.
-/

open scoped LaurentSeries

namespace NT0349CompletedLaurentFrobenius

noncomputable section

variable (k : Type*) [Field k] [Finite k]

private def coefficientFrobenius :
    AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := by
  letI : Fintype k := Fintype.ofFinite k
  exact FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

private def coefficientMap (f : AlgebraicClosure k →+* AlgebraicClosure k) :
    (AlgebraicClosure k)⸨X⸩ →+* (AlgebraicClosure k)⸨X⸩ where
  toFun x := HahnSeries.map x f
  map_zero' := by
    change HahnSeries.map (0 : (AlgebraicClosure k)⸨X⸩) f.toZeroHom = 0
    exact HahnSeries.map_zero (Γ := ℤ) f.toZeroHom
  map_one' := by
    change HahnSeries.map (1 : (AlgebraicClosure k)⸨X⸩) f.toMonoidWithZeroHom = 1
    exact HahnSeries.map_one (Γ := ℤ) f.toMonoidWithZeroHom
  map_add' x y := by
    change HahnSeries.map (x + y) f.toAddMonoidHom =
      HahnSeries.map x f.toAddMonoidHom + HahnSeries.map y f.toAddMonoidHom
    exact HahnSeries.map_add (Γ := ℤ) f.toAddMonoidHom
  map_mul' x y := by
    change HahnSeries.map (x * y) f.toNonUnitalRingHom =
      HahnSeries.map x f.toNonUnitalRingHom * HahnSeries.map y f.toNonUnitalRingHom
    exact HahnSeries.map_mul (Γ := ℤ) f.toNonUnitalRingHom

/-- Arithmetic Frobenius on the completed unramified Laurent field. -/
def frobenius :
    (AlgebraicClosure k)⸨X⸩ ≃+* (AlgebraicClosure k)⸨X⸩ where
  toFun := coefficientMap k (coefficientFrobenius k).toRingHom
  invFun := coefficientMap k (coefficientFrobenius k).symm.toRingHom
  left_inv x := by
    ext m
    change (coefficientFrobenius k).symm ((coefficientFrobenius k) (x.coeff m)) =
      x.coeff m
    exact (coefficientFrobenius k).symm_apply_apply _
  right_inv x := by
    ext m
    change (coefficientFrobenius k) ((coefficientFrobenius k).symm (x.coeff m)) =
      x.coeff m
    exact (coefficientFrobenius k).apply_symm_apply _
  map_add' := map_add (coefficientMap k (coefficientFrobenius k).toRingHom)
  map_mul' := map_mul (coefficientMap k (coefficientFrobenius k).toRingHom)

@[simp] theorem frobenius_coeff
    (x : (AlgebraicClosure k)⸨X⸩) (m : ℤ) :
    (frobenius k x).coeff m = x.coeff m ^ Nat.card k := by
  letI : Fintype k := Fintype.ofFinite k
  simp [frobenius, coefficientMap, coefficientFrobenius, Nat.card_eq_fintype_card]

end
end NT0349CompletedLaurentFrobenius

namespace NT0349CompletedLaurentFrobenius

noncomputable section

variable (k : Type*) [Field k] [Finite k]

/-- The coefficientwise embedding of the base Laurent field. -/
private def baseMap : k⸨X⸩ →+* (AlgebraicClosure k)⸨X⸩ where
  toFun x := HahnSeries.map x (algebraMap k (AlgebraicClosure k))
  map_zero' := by
    change HahnSeries.map (0 : k⸨X⸩)
      (algebraMap k (AlgebraicClosure k)).toZeroHom = 0
    exact HahnSeries.map_zero (Γ := ℤ) _
  map_one' := by
    change HahnSeries.map (1 : k⸨X⸩)
      (algebraMap k (AlgebraicClosure k)).toMonoidWithZeroHom = 1
    exact HahnSeries.map_one (Γ := ℤ) _
  map_add' x y := by
    change HahnSeries.map (x + y)
      (algebraMap k (AlgebraicClosure k)).toAddMonoidHom = _
    exact HahnSeries.map_add (Γ := ℤ) _
  map_mul' x y := by
    change HahnSeries.map (x * y)
      (algebraMap k (AlgebraicClosure k)).toNonUnitalRingHom = _
    exact HahnSeries.map_mul (Γ := ℤ) _

/-- The completed unramified Frobenius fixes the Laurent base field. -/
theorem frobenius_baseMap (x : k⸨X⸩) :
    frobenius k (baseMap k x) = baseMap k x := by
  ext m
  change (coefficientFrobenius k)
      (algebraMap k (AlgebraicClosure k) (x.coeff m)) =
    algebraMap k (AlgebraicClosure k) (x.coeff m)
  exact (coefficientFrobenius k).commutes (x.coeff m)

/-- The completed unramified Laurent field as an algebra over the Laurent
field with finite coefficients. -/
@[reducible] def baseAlgebra :
    Algebra k⸨X⸩ (AlgebraicClosure k)⸨X⸩ :=
  RingHom.toAlgebra (baseMap k)

/-- Arithmetic Frobenius as an actual algebra automorphism of the completed
unramified field over the base Laurent field. -/
def frobeniusAlgEquiv :
    letI : Algebra k⸨X⸩ (AlgebraicClosure k)⸨X⸩ := baseAlgebra k
    (AlgebraicClosure k)⸨X⸩ ≃ₐ[k⸨X⸩] (AlgebraicClosure k)⸨X⸩ := by
  letI : Algebra k⸨X⸩ (AlgebraicClosure k)⸨X⸩ := baseAlgebra k
  exact
    { frobenius k with
      commutes' := frobenius_baseMap k }

end
end NT0349CompletedLaurentFrobenius

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Generic semilinear lift construction adapted from
ClassFieldTheory/LubinTate/EqualCharacteristic/CompletedLevel/CompletedFrobeniusLift.lean.
-/

namespace NT0349CompletedFrobeniusLiftCore

noncomputable section

variable (A E : Type*) [Field A] [Field E] [Algebra A E]

@[reducible] def originalAlgebra : Algebra A E := inferInstance

/-- The algebra structure on a level field obtained by twisting the base
scalar map through a field automorphism. -/
@[reducible] def twistedAlgebra (φ : A ≃+* A) : Algebra A E :=
  RingHom.toAlgebra
    ((@algebraMap A E _ _ (originalAlgebra A E)).comp φ.toRingHom)

/-- A prescribed semilinear lift on a simple level field. The polynomial
invariance and transformed-root hypotheses are the exact arithmetic data
supplied by the completed Lubin–Tate construction. -/
def semilinearLift (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0) : E →+* E :=
  @AlgHom.toRingHom A E E _ _ _ (originalAlgebra A E)
    (twistedAlgebra A E φ)
    (@PowerBasis.lift E _ A _ (originalAlgebra A E) E _
      (twistedAlgebra A E φ) pb y hy)

theorem semilinearLift_gen (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0) :
    semilinearLift A E pb φ y hy pb.gen = y := by
  exact @PowerBasis.lift_gen E _ A _ (originalAlgebra A E) E _
    (twistedAlgebra A E φ) pb y hy

theorem semilinearLift_algebraMap (pb : PowerBasis A E)
    (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0) (a : A) :
    semilinearLift A E pb φ y hy (algebraMap A E a) =
      algebraMap A E (φ a) := by
  exact (@AlgHom.commutes A E E _ _ _
    (originalAlgebra A E) (twistedAlgebra A E φ)
    (@PowerBasis.lift E _ A _ (originalAlgebra A E) E _
      (twistedAlgebra A E φ) pb y hy) a)

end
end NT0349CompletedFrobeniusLiftCore

namespace NT0349CompletedFrobeniusLiftCore

noncomputable section

variable (A E : Type*) [Field A] [Field E] [Algebra A E]

/-- A semilinear lift is onto when its transformed primitive generator
itself generates the whole finite level. -/
theorem semilinearLift_surjective
    (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0)
    (hgen : Algebra.adjoin A ({y} : Set E) = ⊤) :
    Function.Surjective (semilinearLift A E pb φ y hy) := by
  let δ : E →+* E := semilinearLift A E pb φ y hy
  let R : Subring E := δ.range
  have hbase (a : A) : algebraMap A E a ∈ R := by
    refine ⟨algebraMap A E (φ.symm a), ?_⟩
    change δ (algebraMap A E (φ.symm a)) = algebraMap A E a
    rw [show δ = semilinearLift A E pb φ y hy by rfl,
      semilinearLift_algebraMap, φ.apply_symm_apply]
  let S : Subalgebra A E := { R with algebraMap_mem' := hbase }
  have hyS : y ∈ S := by
    refine ⟨pb.gen, ?_⟩
    exact semilinearLift_gen A E pb φ y hy
  have hle : Algebra.adjoin A ({y} : Set E) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hyS
  rw [hgen] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

/-- The completed semilinear lift as an actual ring automorphism. -/
def semilinearLiftEquiv
    (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0)
    (hgen : Algebra.adjoin A ({y} : Set E) = ⊤) : E ≃+* E :=
  RingEquiv.ofBijective (semilinearLift A E pb φ y hy)
    ⟨(semilinearLift A E pb φ y hy).injective,
      semilinearLift_surjective A E pb φ y hy hgen⟩

end
end NT0349CompletedFrobeniusLiftCore

namespace NT0349CompletedFrobeniusLiftCore

noncomputable section

variable (A E : Type*) [Field A] [Field E] [Algebra A E]

@[simp] theorem semilinearLiftEquiv_gen
    (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0)
    (hgen : Algebra.adjoin A ({y} : Set E) = ⊤) :
    semilinearLiftEquiv A E pb φ y hy hgen pb.gen = y :=
  semilinearLift_gen A E pb φ y hy

@[simp] theorem semilinearLiftEquiv_algebraMap
    (pb : PowerBasis A E) (φ : A ≃+* A) (y : E)
    (hy : @Polynomial.aeval A E _ _ (twistedAlgebra A E φ) y
      (@minpoly A E _ _ (originalAlgebra A E) pb.gen) = 0)
    (hgen : Algebra.adjoin A ({y} : Set E) = ⊤) (a : A) :
    semilinearLiftEquiv A E pb φ y hy hgen (algebraMap A E a) =
      algebraMap A E (φ a) :=
  semilinearLift_algebraMap A E pb φ y hy a

end
end NT0349CompletedFrobeniusLiftCore

namespace NT0349CompletedActualGeneration

noncomputable section
open scoped LaurentSeries

variable (k : Type*) [Field k] [Finite k]

abbrev Base := (AlgebraicClosure k)⸨X⸩

private def t : Base k := HahnSeries.single 1 1

private def iteratePolynomial : ℕ → Polynomial (Base k)
  | 0 => Polynomial.X
  | n + 1 =>
      (iteratePolynomial n) ^ Nat.card k +
        Polynomial.C (t k) * iteratePolynomial n

/-- The actual completed primitive polynomial over the maximal
unramified Laurent base. -/
def primitivePolynomial (n : ℕ) : Polynomial (Base k) :=
  (iteratePolynomial k n) ^ (Nat.card k - 1) + Polynomial.C (t k)

private theorem iteratePolynomial_monic_degree (n : ℕ) :
    (iteratePolynomial k n).Monic ∧
      (iteratePolynomial k n).natDegree = Nat.card k ^ n := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
      obtain ⟨hm, hd⟩ := ih
      let P := iteratePolynomial k n
      have hq : 1 < Nat.card k := Finite.one_lt_card
      have hlt : (Polynomial.C (t k) * P).natDegree <
          (P ^ Nat.card k).natDegree := by
        rw [Polynomial.natDegree_pow, hd]
        have hle : (Polynomial.C (t k) * P).natDegree ≤ P.natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        rw [hd] at hle
        exact lt_of_le_of_lt hle (by
          nlinarith [pow_pos (Nat.card_pos (α := k)) n])
      constructor
      · change (P ^ Nat.card k + Polynomial.C (t k) * P).Monic
        exact (hm.pow _).add_of_left (Polynomial.degree_lt_degree hlt)
      · change (P ^ Nat.card k + Polynomial.C (t k) * P).natDegree = _
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_pow, hd, pow_succ]
        exact Nat.mul_comm _ _

/-- The completed primitive polynomial is monic of degree
`(q-1)q^n`. -/
theorem primitivePolynomial_monic_natDegree (n : ℕ) :
    (primitivePolynomial k n).Monic ∧
      (primitivePolynomial k n).natDegree =
        (Nat.card k - 1) * Nat.card k ^ n := by
  obtain ⟨hm, hd⟩ := iteratePolynomial_monic_degree k n
  let P := iteratePolynomial k n
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hlt : (Polynomial.C (t k)).natDegree <
      (P ^ (Nat.card k - 1)).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, hd]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hq)
      (pow_pos Nat.card_pos _)
  constructor
  · change (P ^ (Nat.card k - 1) + Polynomial.C (t k)).Monic
    exact (hm.pow _).add_of_left (Polynomial.degree_lt_degree hlt)
  · change (P ^ (Nat.card k - 1) + Polynomial.C (t k)).natDegree = _
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_pow, hd]

abbrev Level (n : ℕ) := (primitivePolynomial k n).SplittingField

private theorem primitivePolynomial_degree_ne_zero (n : ℕ) :
    (primitivePolynomial k n).degree ≠ 0 := by
  obtain ⟨hm, hd⟩ := primitivePolynomial_monic_natDegree k n
  rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
  exact_mod_cast (Nat.mul_pos
    (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k))
    (Nat.pow_pos Nat.card_pos)).ne'

/-- Chosen root of the actual completed primitive polynomial. -/
def root (n : ℕ) : Level k n :=
  Polynomial.rootOfSplits
    (Polynomial.SplittingField.splits (primitivePolynomial k n))
    (by
      simpa only [Polynomial.degree_map] using
        primitivePolynomial_degree_ne_zero k n)

theorem root_isRoot (n : ℕ) :
    ((primitivePolynomial k n).map (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))).IsRoot
      (root k n) := by
  exact Polynomial.eval_rootOfSplits
    (Polynomial.SplittingField.splits (primitivePolynomial k n))
    (by simpa only [Polynomial.degree_map] using
      primitivePolynomial_degree_ne_zero k n)

omit [Finite k] in
private theorem iteratePolynomial_eval (n : ℕ) {D : Type*}
    [Field D] [Algebra (Base k) D] (x : D) :
    Polynomial.eval x
      ((iteratePolynomial k n).map
        (algebraMap (Base k) D)) =
      (Nat.rec (motive := fun _ => D → D)
        (fun y => y)
        (fun _ f y => f y ^ Nat.card k +
          algebraMap (Base k) D (t k) * f y) n) x := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
      simp [iteratePolynomial, ih]

/-- The chosen point in the completed splitting field satisfies the
actual Lubin–Tate primitive equation. -/
theorem root_equation (n : ℕ) :
    ((Nat.rec (motive := fun _ => Level k n → Level k n)
        (fun y => y)
        (fun _ f y => f y ^ Nat.card k +
          algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (t k) * f y) n) (root k n)) ^
          (Nat.card k - 1) +
        algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (t k) = 0 := by
  have hr := root_isRoot k n
  change Polynomial.eval (root k n)
    ((primitivePolynomial k n).map
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))) = 0 at hr
  unfold primitivePolynomial at hr
  simp only [Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_C] at hr
  have hev :
      Polynomial.eval (root k n)
        (((iteratePolynomial k n).map
          (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))) ^ (Nat.card k - 1)) =
      (Polynomial.eval (root k n)
        ((iteratePolynomial k n).map
          (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)))) ^ (Nat.card k - 1) := by
    exact Polynomial.eval_pow (p :=
      (iteratePolynomial k n).map
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)))
      (x := root k n) (n := Nat.card k - 1)
  calc
    _ =
        (Polynomial.eval (root k n)
          ((iteratePolynomial k n).map
            (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)))) ^
          (Nat.card k - 1) +
        algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (t k) := by
          rw [iteratePolynomial_eval]
    _ = 0 := by
      rw [← hev]
      exact hr

/-- The coefficient field acts on the completed level through the
constant Laurent series and splitting-field scalar map. -/
def coefficientHom (n : ℕ) : k →+* Level k n :=
  (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)).comp
    (algebraMap (AlgebraicClosure k) (Base k) |>.comp
      (algebraMap k (AlgebraicClosure k)))

private instance levelCharP (n : ℕ) : CharP (NT0349CompletedActualGeneration.Level k n) (ringChar k) :=
  charP_of_injective_ringHom
    (coefficientHom k n).injective (ringChar k)

private def levelUniformizer (n : ℕ) : Level k n :=
  algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (t k)

/-- The algebraic iterate in the completed level field. -/
def levelIterate (n : ℕ) : ℕ → Level k n → Level k n
  | 0, x => x
  | m + 1, x =>
      (levelIterate n m x) ^ Nat.card k +
        levelUniformizer k n * levelIterate n m x

omit [Finite k] in
private theorem levelIterate_eq_rec (n m : ℕ) (x : Level k n) :
    levelIterate k n m x =
      (Nat.rec (motive := fun _ => Level k n → Level k n)
        (fun y => y)
        (fun _ f y => f y ^ Nat.card k +
          algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (t k) * f y) m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (levelIterate k n m x) ^ Nat.card k +
        levelUniformizer k n * levelIterate k n m x = _
      rw [ih]
      rfl

theorem root_equation_iterate (n : ℕ) :
    (levelIterate k n n (root k n)) ^ (Nat.card k - 1) +
      levelUniformizer k n = 0 := by
  rw [levelIterate_eq_rec]
  exact root_equation k n

/-- The actual splitting-field point is killed at level `n+1`. -/
theorem root_torsion (n : ℕ) :
    levelIterate k n (n + 1) (root k n) = 0 := by
  change (levelIterate k n n (root k n)) ^ Nat.card k +
    levelUniformizer k n * levelIterate k n n (root k n) = 0
  have h := root_equation_iterate k n
  calc
    _ = levelIterate k n n (root k n) *
      ((levelIterate k n n (root k n)) ^ (Nat.card k - 1) +
        levelUniformizer k n) := by
      rw [mul_add, mul_comm (levelIterate k n n (root k n))
        (levelUniformizer k n), ← pow_succ']
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')]
    _ = 0 := by rw [h, mul_zero]

/-- Primitivity: the chosen point is not killed one level early. -/
theorem root_not_torsion_pred (n : ℕ) :
    levelIterate k n n (root k n) ≠ 0 := by
  intro hzero
  have heq := root_equation_iterate k n
  rw [hzero, zero_pow, zero_add] at heq
  · have ht : (t k) ≠ 0 := by
      change (HahnSeries.single 1 1 : Base k) ≠ 0
      simp
    exact (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)).injective.ne ht
      (by simpa [levelUniformizer] using heq)
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card k)

omit [Finite k] in
/-- The polynomial iterate evaluates to the ambient Lubin–Tate iterate in
every scalar extension of the completed Laurent base. -/
theorem primitivePolynomial_eval (n : ℕ) {D : Type*}
    [Field D] [Algebra (Base k) D] (x : D) :
    Polynomial.eval x
      ((primitivePolynomial k n).map (algebraMap (Base k) D)) =
      ((Nat.rec (motive := fun _ => D → D)
        (fun y => y)
        (fun _ f y => f y ^ Nat.card k +
          algebraMap (Base k) D (t k) * f y) n) x) ^
          (Nat.card k - 1) + algebraMap (Base k) D (t k) := by
  unfold primitivePolynomial
  simp only [Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_C]
  rw [Polynomial.eval_pow (p :=
    (iteratePolynomial k n).map (algebraMap (Base k) D))
    (x := x) (n := Nat.card k - 1)]
  rw [iteratePolynomial_eval]

end
end NT0349CompletedActualGeneration

namespace NT0349CompletedActualGeneration

noncomputable section

variable (k : Type*) [Field k] [Finite k]

private abbrev IntegralRing := PowerSeries (AlgebraicClosure k)

private def integralT : IntegralRing k := PowerSeries.X

private def integralIterate : ℕ → Polynomial (IntegralRing k)
  | 0 => Polynomial.X
  | m + 1 =>
      (integralIterate m) ^ Nat.card k +
        Polynomial.C (integralT k) * integralIterate m

private def integralPrimitive (n : ℕ) : Polynomial (IntegralRing k) :=
  (integralIterate k n) ^ (Nat.card k - 1) +
    Polynomial.C (integralT k)

omit [Finite k] in
private theorem integralIterate_map (n : ℕ) :
    (integralIterate k n).map
      (algebraMap (IntegralRing k) (Base k)) =
      iteratePolynomial k n := by
  induction n with
  | zero => simp [integralIterate, iteratePolynomial]
  | succ n ih =>
      unfold integralIterate iteratePolynomial
      simp only [Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_C]
      rw [ih]
      have hX : (algebraMap (IntegralRing k) (Base k))
          (PowerSeries.X : IntegralRing k) = t k := by
        simp [t]
      rw [show integralT k = (PowerSeries.X : IntegralRing k) by rfl, hX]

omit [Finite k] in
private theorem integralPrimitive_map (n : ℕ) :
    (integralPrimitive k n).map
      (algebraMap (IntegralRing k) (Base k)) =
      primitivePolynomial k n := by
  unfold integralPrimitive primitivePolynomial
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [integralIterate_map]
  have hX : (algebraMap (IntegralRing k) (Base k))
      (PowerSeries.X : IntegralRing k) = t k := by
    simp [t]
  rw [show integralT k = (PowerSeries.X : IntegralRing k) by rfl, hX]

omit [Finite k] in
private theorem integralIterate_modX (n : ℕ) :
    (integralIterate k n).map
      (PowerSeries.constantCoeff (R := AlgebraicClosure k)) =
      Polynomial.X ^ Nat.card k ^ n := by
  induction n with
  | zero => simp [integralIterate]
  | succ n ih =>
      unfold integralIterate
      simp only [Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_C]
      rw [ih]
      simp [integralT, ← pow_mul, pow_succ, Nat.mul_comm]

omit [Finite k] in
private theorem integralPrimitive_modX (n : ℕ) :
    (integralPrimitive k n).map
      (PowerSeries.constantCoeff (R := AlgebraicClosure k)) =
      Polynomial.X ^
        ((Nat.card k - 1) * Nat.card k ^ n) := by
  unfold integralPrimitive
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [integralIterate_modX]
  simp [integralT, ← pow_mul, Nat.mul_comm]

private theorem integralPrimitive_monic_degree (n : ℕ) :
    (integralPrimitive k n).Monic ∧
      (integralPrimitive k n).natDegree =
        (Nat.card k - 1) * Nat.card k ^ n := by
  let P := integralPrimitive k n
  have hmap := primitivePolynomial_monic_natDegree k n
  have hident := integralPrimitive_map k n
  have hinj : Function.Injective
      (algebraMap (IntegralRing k) (Base k)) := by
    change Function.Injective (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure k))
    exact HahnSeries.ofPowerSeries_injective
  have hmonic : P.Monic := by
    apply Polynomial.monic_of_injective
      (f := algebraMap (IntegralRing k) (Base k))
      hinj
    simpa only [P, hident] using hmap.1
  refine ⟨hmonic, ?_⟩
  have hdeg := hmonic.natDegree_map
    (algebraMap (IntegralRing k) (Base k))
  rw [hident] at hdeg
  exact hdeg.symm.trans hmap.2

private theorem integralPrimitive_coeff_zero (n : ℕ) :
    (integralPrimitive k n).coeff 0 = (PowerSeries.X : IntegralRing k) := by
  have hzero (m : ℕ) : (integralIterate k m).eval 0 = 0 := by
    induction m with
    | zero => simp [integralIterate]
    | succ m ih => simp [integralIterate, ih, Nat.card_pos.ne']
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [integralPrimitive, hzero,
    ne_of_gt (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card k)), integralT]

omit [Finite k] in
private theorem X_notMem_span_X_sq :
    (PowerSeries.X : IntegralRing k) ∉
      (Ideal.span ({PowerSeries.X} : Set (IntegralRing k))) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  obtain ⟨a, ha⟩ := h
  have hunit : IsUnit (PowerSeries.X : IntegralRing k) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := AlgebraicClosure k))
    simpa [pow_two, mul_assoc] using ha.symm
  exact PowerSeries.X_prime.2.1 hunit

private theorem integralPrimitive_isEisensteinAt (n : ℕ) :
    (integralPrimitive k n).IsEisensteinAt
      (Ideal.span ({PowerSeries.X} : Set (IntegralRing k))) := by
  let Q := integralPrimitive k n
  let d := (Nat.card k - 1) * Nat.card k ^ n
  have hm : Q.Monic := (integralPrimitive_monic_degree k n).1
  refine hm.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff ((integralPrimitive k n).coeff i) =
          (Polynomial.X ^ d : Polynomial (AlgebraicClosure k)).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg
          (fun p : Polynomial (AlgebraicClosure k) => p.coeff i)
          (integralPrimitive_modX k n)
    have hid : i < d := by
      simpa [Q, d, (integralPrimitive_monic_degree k n).2] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [integralPrimitive_coeff_zero]
    exact X_notMem_span_X_sq k

private theorem integralPrimitive_irreducible (n : ℕ) :
    Irreducible (integralPrimitive k n) := by
  apply (integralPrimitive_isEisensteinAt k n).irreducible
    PowerSeries.span_X_isPrime
    (integralPrimitive_monic_degree k n).1.isPrimitive
  rw [(integralPrimitive_monic_degree k n).2]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k))
    (Nat.pow_pos Nat.card_pos)

/-- The actual primitive polynomial remains irreducible over the
completed maximal unramified Laurent base. -/
theorem primitivePolynomial_irreducible (n : ℕ) :
    Irreducible (primitivePolynomial k n) := by
  have hmap :
      Irreducible
        ((integralPrimitive k n).map
          (algebraMap (IntegralRing k) (Base k))) :=
    ((integralPrimitive_monic_degree k n).1.irreducible_iff_irreducible_map_fraction_map).mp
      (integralPrimitive_irreducible k n)
  rwa [integralPrimitive_map] at hmap

theorem root_minpoly (n : ℕ) :
    minpoly (Base k) (root k n) = primitivePolynomial k n := by
  have hr : Polynomial.aeval (root k n)
      (primitivePolynomial k n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact root_isRoot k n
  have hmin := minpoly.eq_of_irreducible
    (primitivePolynomial_irreducible k n) hr
  rw [(primitivePolynomial_monic_natDegree k n).1.leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm


end
end NT0349CompletedActualGeneration

namespace NT0349CompletedActualGeneration

noncomputable section

variable (k : Type*) [Field k] [Finite k]

private def completedFrobenius : Base k ≃+* Base k :=
  NT0349CompletedLaurentFrobenius.frobenius k

private theorem completedFrobenius_t :
    completedFrobenius k (t k) = t k := by
  ext m
  change ((NT0349CompletedLaurentFrobenius.frobenius k) (t k)).coeff m =
    (t k).coeff m
  rw [NT0349CompletedLaurentFrobenius.frobenius_coeff]
  by_cases hm : m = 1
  · subst m
    simp [t]
  · simp [t, hm, Nat.card_pos.ne']

private theorem iteratePolynomial_frobenius (n : ℕ) :
    (iteratePolynomial k n).map
      (completedFrobenius k).toRingHom =
      iteratePolynomial k n := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
      unfold iteratePolynomial
      simp only [Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_C]
      rw [ih, show (completedFrobenius k).toRingHom (t k) = t k from
        completedFrobenius_t k]

theorem primitivePolynomial_frobenius (n : ℕ) :
    (primitivePolynomial k n).map
      (completedFrobenius k).toRingHom =
      primitivePolynomial k n := by
  unfold primitivePolynomial
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [iteratePolynomial_frobenius,
    show (completedFrobenius k).toRingHom (t k) = t k from
      completedFrobenius_t k]

end
end NT0349CompletedActualGeneration

namespace NT0349CompletedActualGeneration

noncomputable section

variable (k : Type*) [Field k] [Finite k]

omit [Finite k] in
private theorem levelIterate_eq_bracketIterate (n m : ℕ)
    (x : Level k n) :
    levelIterate k n m x =
      NT0349CompletedBracketAdjoin.piIterate
        (Nat.card k) (levelUniformizer k n) m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (levelIterate k n m x) ^ Nat.card k +
        levelUniformizer k n * levelIterate k n m x = _
      rw [ih]
      rfl

private theorem root_bracket_torsion (n : ℕ) :
    NT0349CompletedBracketAdjoin.piIterate
        (Nat.card k) (levelUniformizer k n) (n + 1) (root k n) = 0 := by
  rw [← levelIterate_eq_bracketIterate]
  exact root_torsion k n

private theorem root_bracket_primitive (n : ℕ) :
    NT0349CompletedBracketAdjoin.piIterate
        (Nat.card k) (levelUniformizer k n) n (root k n) ≠ 0 := by
  rw [← levelIterate_eq_bracketIterate]
  exact root_not_torsion_pred k n

private theorem root_bracket_equation (n : ℕ) :
    (NT0349CompletedBracketAdjoin.piIterate
        (Nat.card k) (levelUniformizer k n) n (root k n)) ^
          (Nat.card k - 1) + levelUniformizer k n = 0 := by
  rw [← levelIterate_eq_bracketIterate]
  exact root_equation_iterate k n

/-- Unit parameter brackets of the actual completed primitive point. -/
def unitParameterRoot (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) : Level k n :=
  NT0349CompletedBracketAdjoin.bracket (Nat.card k)
    (coefficientHom k n) (levelUniformizer k n) (n + 1)
    (NT0349CompletedBracketAdjoin.unitParameterUnit n a : PowerSeries k)
    (root k n)

theorem unitParameterRoot_injective (n : ℕ) :
    Function.Injective (unitParameterRoot k n) := by
  intro a b hab
  apply NT0349CompletedBracketAdjoin.unitParameter_bracket_injective
    (coefficientHom k n) (levelUniformizer k n) n
    (root k n) (root_bracket_torsion k n)
    (root_bracket_primitive k n)
  simpa [unitParameterRoot,
    NT0349CompletedBracketAdjoin.unitParameterUnit_val] using hab

omit [Finite k] in
private theorem primitivePolynomial_eval_bracket (n : ℕ) (x : Level k n) :
    Polynomial.eval x
      ((primitivePolynomial k n).map
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))) =
      (NT0349CompletedBracketAdjoin.piIterate
        (Nat.card k) (levelUniformizer k n) n x) ^
          (Nat.card k - 1) + levelUniformizer k n := by
  rw [primitivePolynomial_eval]
  have hrec := levelIterate_eq_rec k n n x
  rw [← hrec]
  rw [levelIterate_eq_bracketIterate]
  rfl

theorem unitParameterRoot_isRoot (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    ((primitivePolynomial k n).map
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))).IsRoot
        (unitParameterRoot k n a) := by
  change Polynomial.eval (unitParameterRoot k n a)
    ((primitivePolynomial k n).map
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))) = 0
  rw [primitivePolynomial_eval_bracket]
  simpa [unitParameterRoot] using
    NT0349CompletedBracketAdjoin.primitive_equation_unit_bracket
      (coefficientHom k n) (levelUniformizer k n) n
      (NT0349CompletedBracketAdjoin.unitParameterUnit n a)
      (root k n) (root_bracket_torsion k n)
      (root_bracket_equation k n)

theorem unitParameterRoot_mem_rootSet (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    unitParameterRoot k n a ∈
      (primitivePolynomial k n).rootSet (NT0349CompletedActualGeneration.Level k n) := by
  exact Polynomial.mem_rootSet.mpr
    ⟨(primitivePolynomial_monic_natDegree k n).1.ne_zero,
      by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact unitParameterRoot_isRoot k n a⟩

/-- The chosen completed primitive division point generates its entire
splitting field over the completed unramified Laurent base. -/
theorem root_adjoin_eq_top (n : ℕ) :
    Algebra.adjoin (Base k)
      ({root k n} : Set (NT0349CompletedActualGeneration.Level k n)) = ⊤ := by
  apply NT0349CompletedRootFamilyGeneration.primitive_root_generates_of_degree
    (primitivePolynomial k n) (root k n)
    (NT0349CompletedBracketAdjoin.UnitParameter k n)
    (unitParameterRoot k n)
  · exact unitParameterRoot_mem_rootSet k n
  · exact unitParameterRoot_injective k n
  · rw [NT0349CompletedBracketAdjoin.unitParameter_natCard,
      (primitivePolynomial_monic_natDegree k n).2]
  · intro a
    let S : Subalgebra (Base k) (NT0349CompletedActualGeneration.Level k n) :=
      Algebra.adjoin (Base k) ({root k n} : Set (NT0349CompletedActualGeneration.Level k n))
    have ht : levelUniformizer k n ∈ S := by
      exact S.algebraMap_mem _
    have hι : ∀ c : k, coefficientHom k n c ∈ S := by
      intro c
      exact S.algebraMap_mem _
    exact NT0349CompletedBracketAdjoin.bracket_mem_adjoin
      (Nat.card k) (coefficientHom k n)
      (levelUniformizer k n) (n + 1)
      (NT0349CompletedBracketAdjoin.unitParameterUnit n a : PowerSeries k)
      (root k n) ht hι

/-- Every unit bracket of the completed primitive point also generates
the actual completed splitting field. -/
theorem unitRoot_adjoin_eq_top (n : ℕ)
    (a : (PowerSeries k)ˣ) :
    Algebra.adjoin (Base k)
      ({NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        (a : PowerSeries k) (root k n)} : Set (NT0349CompletedActualGeneration.Level k n)) = ⊤ := by
  apply NT0349CompletedBracketAdjoin.unit_bracket_adjoin_eq_top
    (Nat.card k) (coefficientHom k n) (levelUniformizer k n)
    (n + 1) (a : PowerSeries k) (↑(a⁻¹)) (root k n)
  · exact root_adjoin_eq_top k n
  · exact ⟨t k, rfl⟩
  · intro c
    exact ⟨(algebraMap (AlgebraicClosure k) (Base k))
      (algebraMap k (AlgebraicClosure k) c), rfl⟩
  · exact NT0349CompletedBracketAdjoin.bracket_unit_recover
      (coefficientHom k n) (levelUniformizer k n) n
      a (root k n) (root_bracket_torsion k n)

/-- Actual primitive power basis of the completed level field. -/
def rootPowerBasis (n : ℕ) : PowerBasis (Base k) (NT0349CompletedActualGeneration.Level k n) :=
  PowerBasis.ofAdjoinEqTop
    ⟨primitivePolynomial k n,
      (primitivePolynomial_monic_natDegree k n).1,
      by
        rw [← Polynomial.eval_map]
        exact root_isRoot k n⟩
    (root_adjoin_eq_top k n)

@[simp] theorem rootPowerBasis_gen (n : ℕ) :
    (rootPowerBasis k n).gen = root k n :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end
end NT0349CompletedActualGeneration

namespace NT0349CompletedActualGeneration

noncomputable section

variable (k : Type*) [Field k] [Finite k]

private theorem unitRoot_isRoot (n : ℕ) (a : (PowerSeries k)ˣ) :
    ((primitivePolynomial k n).map
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))).IsRoot
        (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
          (coefficientHom k n) (levelUniformizer k n) (n + 1)
          (a : PowerSeries k) (root k n)) := by
  change Polynomial.eval
      (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        (a : PowerSeries k) (root k n))
      ((primitivePolynomial k n).map
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n))) = 0
  rw [primitivePolynomial_eval_bracket]
  exact NT0349CompletedBracketAdjoin.primitive_equation_unit_bracket
    (coefficientHom k n) (levelUniformizer k n) n
    a (root k n) (root_bracket_torsion k n)
    (root_bracket_equation k n)

private theorem unitRoot_twisted_minpoly (n : ℕ) (a : (PowerSeries k)ˣ) :
    @Polynomial.aeval (Base k) (NT0349CompletedActualGeneration.Level k n) _ _
      (NT0349CompletedFrobeniusLiftCore.twistedAlgebra
        (Base k) (NT0349CompletedActualGeneration.Level k n) (completedFrobenius k))
      (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        (a : PowerSeries k) (root k n))
      (minpoly (Base k) (root k n)) = 0 := by
  rw [root_minpoly]
  change Polynomial.eval₂
    ((algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)).comp
      (completedFrobenius k).toRingHom)
    (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
      (coefficientHom k n) (levelUniformizer k n) (n + 1)
      (a : PowerSeries k) (root k n))
    (primitivePolynomial k n) = 0
  rw [← Polynomial.eval₂_map, primitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact unitRoot_isRoot k n a

/-- The actual semilinear Frobenius automorphism of the completed
primitive level, prescribed on the primitive root by a unit bracket. -/
def completedFrobeniusLift (n : ℕ) (a : (PowerSeries k)ˣ) :
    Level k n ≃+* Level k n :=
  NT0349CompletedFrobeniusLiftCore.semilinearLiftEquiv
    (Base k) (NT0349CompletedActualGeneration.Level k n) (rootPowerBasis k n)
    (completedFrobenius k)
    (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
      (coefficientHom k n) (levelUniformizer k n) (n + 1)
      (a : PowerSeries k) (root k n))
    (by
      rw [rootPowerBasis_gen]
      exact unitRoot_twisted_minpoly k n a)
    (unitRoot_adjoin_eq_top k n a)

@[simp] theorem completedFrobeniusLift_root (n : ℕ)
    (a : (PowerSeries k)ˣ) :
    completedFrobeniusLift k n a (root k n) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        (a : PowerSeries k) (root k n) := by
  change (NT0349CompletedFrobeniusLiftCore.semilinearLiftEquiv
    (Base k) (NT0349CompletedActualGeneration.Level k n) (rootPowerBasis k n)
    (completedFrobenius k) _ _ _) (root k n) = _
  change (NT0349CompletedFrobeniusLiftCore.semilinearLiftEquiv
    (Base k) (NT0349CompletedActualGeneration.Level k n) (rootPowerBasis k n)
    (completedFrobenius k) _ _ _)
    (rootPowerBasis k n).gen = _
  exact NT0349CompletedFrobeniusLiftCore.semilinearLiftEquiv_gen
    (Base k) (NT0349CompletedActualGeneration.Level k n) (rootPowerBasis k n)
    (completedFrobenius k) _ _ _

@[simp] theorem completedFrobeniusLift_base (n : ℕ)
    (a : (PowerSeries k)ˣ) (b : Base k) :
    completedFrobeniusLift k n a
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) b) =
    algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (completedFrobenius k b) := by
  exact NT0349CompletedFrobeniusLiftCore.semilinearLiftEquiv_algebraMap
    (Base k) (NT0349CompletedActualGeneration.Level k n) (rootPowerBasis k n)
    (completedFrobenius k) _ _ _ b

/-- A power-series unit whose first `n+1` coefficients are those of one
fixes the standard primitive point under the prescribed completed lift. -/
theorem completedFrobeniusLift_root_fixed_of_coeff_eq
    (n : ℕ) (a : (PowerSeries k)ˣ)
    (ha : ∀ j < n + 1,
      PowerSeries.coeff j (a : PowerSeries k) =
        PowerSeries.coeff j (1 : PowerSeries k)) :
    completedFrobeniusLift k n a (root k n) = root k n := by
  rw [completedFrobeniusLift_root]
  have hbracket :
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        (a : PowerSeries k) (root k n) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (coefficientHom k n) (levelUniformizer k n) (n + 1)
        1 (root k n) := by
    unfold NT0349CompletedBracketAdjoin.bracket
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha j (Finset.mem_range.mp hj)]
  rw [hbracket]
  simpa using NT0349CompletedBracketAdjoin.bracket_C
    (coefficientHom k n) (levelUniformizer k n) n (1 : k) (root k n)

/-- The coefficientwise embedding of the finite-residue Laurent base
into the completed maximal unramified base. -/
private def finiteLaurentToBase : k⸨X⸩ →+* Base k :=
  NT0349CompletedLaurentFrobenius.baseMap k

private theorem completedFrobenius_finiteLaurent
    (b : k⸨X⸩) :
    completedFrobenius k (finiteLaurentToBase k b) =
      finiteLaurentToBase k b :=
  NT0349CompletedLaurentFrobenius.frobenius_baseMap k b

/-- The genuine scalar map from `k((X))` into the completed primitive
level. -/
private def finiteLaurentToLevel (n : ℕ) : k⸨X⸩ →+* Level k n :=
  (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)).comp
    (finiteLaurentToBase k)

@[reducible] private def finiteLaurentLevelAlgebra (n : ℕ) :
    Algebra k⸨X⸩ (NT0349CompletedActualGeneration.Level k n) :=
  RingHom.toAlgebra (finiteLaurentToLevel k n)

/-- The completed lift fixes the original Laurent base. -/
theorem completedFrobeniusLift_finiteLaurent
    (n : ℕ) (a : (PowerSeries k)ˣ) (b : k⸨X⸩) :
    completedFrobeniusLift k n a
      (finiteLaurentToLevel k n b) =
        finiteLaurentToLevel k n b := by
  rw [finiteLaurentToLevel, RingHom.comp_apply,
    completedFrobeniusLift_base,
    completedFrobenius_finiteLaurent]

/-- The prescribed completed lift as an algebra automorphism over the
original finite-residue Laurent field. -/
def completedFrobeniusAlgEquiv
    (n : ℕ) (a : (PowerSeries k)ˣ) :
    letI := finiteLaurentLevelAlgebra k n
    Level k n ≃ₐ[k⸨X⸩] Level k n := by
  letI := finiteLaurentLevelAlgebra k n
  exact { completedFrobeniusLift k n a with
    commutes' := completedFrobeniusLift_finiteLaurent k n a }

private def completedFrobeniusSubgroup
    (n : ℕ) (a : (PowerSeries k)ˣ) :
    letI := finiteLaurentLevelAlgebra k n
    Subgroup (Level k n ≃ₐ[k⸨X⸩] Level k n) :=
  Subgroup.zpowers (completedFrobeniusAlgEquiv k n a)

private def completedFrobeniusFixedField
    (n : ℕ) (a : (PowerSeries k)ˣ) :
    letI := finiteLaurentLevelAlgebra k n
    IntermediateField k⸨X⸩ (NT0349CompletedActualGeneration.Level k n) := by
  letI := finiteLaurentLevelAlgebra k n
  exact IntermediateField.fixedField
    (completedFrobeniusSubgroup k n a)

/-- Any point fixed by the prescribed lift lies in its cyclic fixed field. -/
theorem mem_completedFrobeniusFixedField
    (n : ℕ) (a : (PowerSeries k)ˣ) (x : Level k n)
    (hx : completedFrobeniusLift k n a x = x) :
    letI := finiteLaurentLevelAlgebra k n
    x ∈ completedFrobeniusFixedField k n a := by
  letI := finiteLaurentLevelAlgebra k n
  rw [completedFrobeniusFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      x ∈ MulAction.fixedBy (NT0349CompletedActualGeneration.Level k n)
        (completedFrobeniusAlgEquiv k n a) := by
    rw [MulAction.mem_fixedBy]
    exact hx
  exact MulAction.mem_fixedBy_zpow hfixed j

/-- If the lift fixes an element of the completed level, then the
Laurent-base field generated by that element lies in the cyclic fixed field. -/
theorem adjoin_le_completedFrobeniusFixedField
    (n : ℕ) (a : (PowerSeries k)ˣ) (x : Level k n)
    (hx : completedFrobeniusLift k n a x = x) :
    letI := finiteLaurentLevelAlgebra k n
    IntermediateField.adjoin k⸨X⸩ ({x} : Set (NT0349CompletedActualGeneration.Level k n)) ≤
      completedFrobeniusFixedField k n a := by
  letI := finiteLaurentLevelAlgebra k n
  apply IntermediateField.adjoin_le_iff.mpr
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  exact mem_completedFrobeniusFixedField k n a x hx

end
end NT0349CompletedActualGeneration

open scoped PowerSeries

namespace NT0349CompletedCoefficientFrobenius

noncomputable section

variable (k : Type*) [Field k] [Finite k]

/-- Arithmetic Frobenius of the algebraic closure of the finite residue field. -/
def coefficientFrobenius :
    AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := by
  letI : Fintype k := Fintype.ofFinite k
  exact FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

@[simp] theorem coefficientFrobenius_apply
    (x : AlgebraicClosure k) :
    coefficientFrobenius k x = x ^ Nat.card k := by
  letI : Fintype k := Fintype.ofFinite k
  simp [coefficientFrobenius, Nat.card_eq_fintype_card]

/-- Frobenius of the completed coefficient ring, fixing X. -/
def powerSeriesFrobenius :
    (AlgebraicClosure k)⟦X⟧ →+* (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (coefficientFrobenius k).toRingHom

@[simp] theorem powerSeriesFrobenius_coeff
    (f : (AlgebraicClosure k)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesFrobenius k f) =
      (PowerSeries.coeff n f) ^ Nat.card k := by
  simp [powerSeriesFrobenius, coefficientFrobenius_apply]

@[simp] theorem powerSeriesFrobenius_X :
    powerSeriesFrobenius k
        (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) =
      PowerSeries.X := by
  simp [powerSeriesFrobenius]

end
end NT0349CompletedCoefficientFrobenius

noncomputable section


open scoped PowerSeries Polynomial

universe u

namespace LubinTate
namespace EqualCharacteristic

variable (k : Type u) [Field k] [Finite k]

private theorem exists_frobenius_eq_mul_add
    (a c : AlgebraicClosure k) :
    ∃ x : AlgebraicClosure k,
      x ^ Nat.card k = a * x + c := by
  let q := Nat.card k
  let P : Polynomial (AlgebraicClosure k) :=
    Polynomial.X ^ q - Polynomial.C a * Polynomial.X - Polynomial.C c
  have hq : 1 < q := Finite.one_lt_card
  have hmain : (Polynomial.X ^ q : Polynomial (AlgebraicClosure k)).Monic :=
    Polynomial.monic_X_pow q
  have hlowerDegree :
      (Polynomial.C a * Polynomial.X + Polynomial.C c :
        Polynomial (AlgebraicClosure k)).degree <
        (Polynomial.X ^ q : Polynomial (AlgebraicClosure k)).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    constructor
    · by_cases ha : a = 0
      · simp [ha]
      · rw [Polynomial.degree_C_mul_X ha]
        exact_mod_cast hq
    · by_cases hc : c = 0
      · simp [hc]
      · rw [Polynomial.degree_C hc]
        exact_mod_cast Nat.zero_lt_one.trans hq
  have hPdegree : P.degree = (q : WithBot ℕ) := by
    dsimp only [P]
    rw [sub_sub]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlowerDegree,
      Polynomial.degree_X_pow]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    rw [hPdegree]
    exact_mod_cast
      (ne_of_gt (Nat.zero_lt_one.trans hq)))
  refine ⟨x, ?_⟩
  change Polynomial.eval x P = 0 at hx
  have hxc : x ^ q - a * x = c := by
    apply sub_eq_zero.mp
    simpa [P, q] using hx
  calc
    x ^ Nat.card k = c + a * x := sub_eq_iff_eq_add.mp hxc
    _ = a * x + c := add_comm _ _

variable {k}

/-- The constant coefficient chosen for a solution of
`phi(epsilon)=u*epsilon`. -/
noncomputable def chosenEqualCharacteristicSemilinearLeadingCoefficient
    (u : k⟦X⟧) :
    AlgebraicClosure k :=
  Classical.choose
    (IsAlgClosed.exists_pow_nat_eq
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k)))

/-- The chosen leading coefficient is a `(q - 1)`st root of the source constant term. -/
theorem chosenEqualCharacteristicSemilinearLeadingCoefficient_pow
    (u : k⟦X⟧) :
    chosenEqualCharacteristicSemilinearLeadingCoefficient u ^
        (Nat.card k - 1) =
      algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k)))

/-- A nonzero source constant term gives a nonzero chosen leading coefficient. -/
theorem chosenEqualCharacteristicSemilinearLeadingCoefficient_ne_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    chosenEqualCharacteristicSemilinearLeadingCoefficient u ≠ 0 := by
  intro hzero
  have hpow := chosenEqualCharacteristicSemilinearLeadingCoefficient_pow u
  rw [hzero, zero_pow] at hpow
  · apply hu
    apply (algebraMap k (AlgebraicClosure k)).injective
    simpa using hpow.symm
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card k)

/-- Coefficients of the exact semilinear solution.  At stage `n+1`, the
new coefficient is chosen as a root of the separable additive polynomial
forced by the first `n+1` coefficient equations. -/
noncomputable def chosenEqualCharacteristicSemilinearCoefficient
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    (n : ℕ) → AlgebraicClosure k
  | 0 => chosenEqualCharacteristicSemilinearLeadingCoefficient u
  | n + 1 =>
      Classical.choose
        (exists_frobenius_eq_mul_add k
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
          (∑ j : Fin (n + 1),
            algebraMap k (AlgebraicClosure k)
                (PowerSeries.coeff (j + 1) u) *
              chosenEqualCharacteristicSemilinearCoefficient u hu (n - j)))
termination_by n => n
decreasing_by
  all_goals exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The zeroth semilinear coefficient is the chosen leading coefficient. -/
@[simp]
theorem chosenEqualCharacteristicSemilinearCoefficient_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    chosenEqualCharacteristicSemilinearCoefficient u hu 0 =
      chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
  rw [chosenEqualCharacteristicSemilinearCoefficient]

/-- Successive semilinear coefficients satisfy the defining Frobenius recursion. -/
theorem chosenEqualCharacteristicSemilinearCoefficient_succ
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) (n : ℕ) :
    chosenEqualCharacteristicSemilinearCoefficient u hu (n + 1) ^ Nat.card k =
      algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) *
          chosenEqualCharacteristicSemilinearCoefficient u hu (n + 1) +
        ∑ j : Fin (n + 1),
          algebraMap k (AlgebraicClosure k)
              (PowerSeries.coeff (j + 1) u) *
            chosenEqualCharacteristicSemilinearCoefficient u hu (n - j) := by
  rw [chosenEqualCharacteristicSemilinearCoefficient]
  exact Classical.choose_spec
    (exists_frobenius_eq_mul_add k
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (∑ j : Fin (n + 1),
        algebraMap k (AlgebraicClosure k)
            (PowerSeries.coeff (j + 1) u) *
          chosenEqualCharacteristicSemilinearCoefficient u hu (n - j)))

/-- The exact power-series solution of the semilinear Hilbert--90 equation
in the completed maximal unramified coefficient ring. -/
noncomputable def equalCharacteristicSemilinearUnit
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.mk (chosenEqualCharacteristicSemilinearCoefficient u hu)

/-- The semilinear unit records the recursively chosen coefficients. -/
@[simp]
theorem equalCharacteristicSemilinearUnit_coeff
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (equalCharacteristicSemilinearUnit u hu) =
      chosenEqualCharacteristicSemilinearCoefficient u hu n := by
  simp [equalCharacteristicSemilinearUnit]

/-- The semilinear unit has nonzero constant coefficient. -/
theorem equalCharacteristicSemilinearUnit_constantCoeff_ne_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    PowerSeries.coeff 0 (equalCharacteristicSemilinearUnit u hu) ≠ 0 := by
  rw [equalCharacteristicSemilinearUnit_coeff,
    chosenEqualCharacteristicSemilinearCoefficient_zero]
  exact chosenEqualCharacteristicSemilinearLeadingCoefficient_ne_zero u hu

/-- The completed theta-intertwining theorem, linear theta-coefficient equation:
`phi(epsilon) = u * epsilon`. -/
theorem equalCharacteristicPowerSeriesFrobenius_semilinearUnit
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
        (equalCharacteristicSemilinearUnit u hu) =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) u *
        equalCharacteristicSemilinearUnit u hu := by
  apply PowerSeries.ext
  intro n
  rw [NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_coeff,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    equalCharacteristicSemilinearUnit_coeff]
  simp only [PowerSeries.coeff_map,
    equalCharacteristicSemilinearUnit_coeff]
  cases n with
  | zero =>
      rw [chosenEqualCharacteristicSemilinearCoefficient_zero]
      simp only [Finset.sum_range_one, Nat.zero_sub,
        chosenEqualCharacteristicSemilinearCoefficient_zero]
      calc
        chosenEqualCharacteristicSemilinearLeadingCoefficient u ^ Nat.card k =
            chosenEqualCharacteristicSemilinearLeadingCoefficient u ^
                (Nat.card k - 1) *
              chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
          have hq : 1 < Nat.card k := Finite.one_lt_card
          rw [← pow_succ]
          congr 1
          omega
        _ = algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) *
              chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
          rw [chosenEqualCharacteristicSemilinearLeadingCoefficient_pow]
  | succ n =>
      rw [chosenEqualCharacteristicSemilinearCoefficient_succ,
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [← Fin.sum_univ_eq_sum_range]
      ac_rfl



section Contracting
variable {R : Type*} [CommRing R]

/-- The recursively determined coefficients of the solution of
`α = β + γ * φ(α)` when `γ(0)=0`. -/
noncomputable def contractingFrobeniusEquationCoeff
    (φ : R →+* R) (γ β : R⟦X⟧) : ℕ → R :=
  Nat.strongRec fun n previous ↦
    PowerSeries.coeff n β +
      ∑ k : Fin n,
        PowerSeries.coeff (k.1 + 1) γ *
          φ (previous (n - 1 - k.1) (by omega))

/-- States the theorem `contractingFrobeniusEquationCoeff_eq`. -/
theorem contractingFrobeniusEquationCoeff_eq
    (φ : R →+* R) (γ β : R⟦X⟧) (n : ℕ) :
    contractingFrobeniusEquationCoeff φ γ β n =
      PowerSeries.coeff n β +
        ∑ k : Fin n,
          PowerSeries.coeff (k.1 + 1) γ *
            φ (contractingFrobeniusEquationCoeff φ γ β (n - 1 - k.1)) := by
  rw [contractingFrobeniusEquationCoeff, Nat.strongRec_eq]
  rfl

/-- The power series obtained from the contracting coefficient recursion. -/
noncomputable def contractingFrobeniusEquationSolution
    (φ : R →+* R) (γ β : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (contractingFrobeniusEquationCoeff φ γ β)

/-- States the theorem `contractingFrobeniusEquationSolution_coeff`. -/
@[simp]
theorem contractingFrobeniusEquationSolution_coeff
    (φ : R →+* R) (γ β : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n
        (contractingFrobeniusEquationSolution φ γ β) =
      contractingFrobeniusEquationCoeff φ γ β n := by
  simp [contractingFrobeniusEquationSolution]

private theorem sum_range_succ_convolution_of_constantCoeff_eq_zero
    (φ : R →+* R) (γ α : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k γ * φ (PowerSeries.coeff (n - k) α) =
      ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) γ *
          φ (PowerSeries.coeff (n - 1 - k) α) := by
  rw [Finset.sum_range_succ']
  simp only [hγ, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  congr 2
  rw [Nat.sub_sub, Nat.add_comm]

/-- The recursively constructed series solves the contracting Frobenius
equation from the contracting Frobenius equation. -/
theorem contractingFrobeniusEquationSolution_spec
    (φ : R →+* R) (γ β : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) :
    contractingFrobeniusEquationSolution φ γ β =
      β + γ * PowerSeries.map φ
        (contractingFrobeniusEquationSolution φ γ β) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_map]
  rw [sum_range_succ_convolution_of_constantCoeff_eq_zero φ γ _ hγ n,
    ← Fin.sum_univ_eq_sum_range,
    contractingFrobeniusEquationSolution_coeff,
    contractingFrobeniusEquationCoeff_eq]
  simp only [contractingFrobeniusEquationSolution_coeff]

/-- Uniqueness of the contracting Frobenius equation.  This is the
coefficientwise replacement for a global valuation argument. -/
theorem contractingFrobeniusEquationSolution_unique
    (φ : R →+* R) (γ β α : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0)
    (hα : α = β + γ * PowerSeries.map φ α) :
    α = contractingFrobeniusEquationSolution φ γ β := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hcoeff := congrArg (PowerSeries.coeff n) hα
      rw [map_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      simp only [PowerSeries.coeff_map] at hcoeff
      rw [sum_range_succ_convolution_of_constantCoeff_eq_zero
        φ γ α hγ n, ← Fin.sum_univ_eq_sum_range] at hcoeff
      rw [contractingFrobeniusEquationSolution_coeff,
        contractingFrobeniusEquationCoeff_eq, hcoeff]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      rw [← contractingFrobeniusEquationSolution_coeff]
      apply ih
      omega

/-- traditional notation form: the unique solution of `α - γ φ(α) = β`. -/
theorem existsUnique_contractingFrobeniusEquation
    (φ : R →+* R) (γ β : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) :
    ∃! α : R⟦X⟧, α - γ * PowerSeries.map φ α = β := by
  refine ⟨contractingFrobeniusEquationSolution φ γ β, ?_, ?_⟩
  · apply (sub_eq_iff_eq_add).2
    exact contractingFrobeniusEquationSolution_spec φ γ β hγ
  · intro α hα
    apply contractingFrobeniusEquationSolution_unique φ γ β α hγ
    rw [sub_eq_iff_eq_add] at hα
    exact hα


end Contracting

noncomputable def equalCharacteristicPowerSeriesTail
    {R : Type*} [Semiring R] (a : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) a

theorem thetaBeta_mul_X (k : Type*) [Field k] [Finite k]
    (b : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.X * equalCharacteristicPowerSeriesTail
      (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k) =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k := by
  have h := PowerSeries.eq_X_mul_shift_add_const
    (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k)
  have hc : PowerSeries.constantCoeff
    (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k) = 0 := by
    rw [map_sub]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_coeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    ring
  simpa [equalCharacteristicPowerSeriesTail, hc] using h.symm

/-- The target prime `bar_pi = uT` in the completed maximal-unramified
coefficient ring. -/
noncomputable def equalCharacteristicDirectCompletedTargetUniformizer
    (u : k⟦X⟧ˣ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
    PowerSeries.X

/-- The direct-orientation contracting coefficient
`gamma_j = u⁻¹ T^(q^j-1)`. -/
noncomputable def equalCharacteristicDirectThetaGamma
    (u : k⟦X⟧ˣ) (j : ℕ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
      ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
    PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index direct theta gamma terms have zero constant coefficient. -/
theorem equalCharacteristicDirectThetaGamma_constantCoeff
    (u : k⟦X⟧ˣ) (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicDirectThetaGamma u j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicDirectThetaGamma, hpow.ne']

/-- Clearing the direct gamma by the target prime `uT` gives
`T^(q^j)`. -/
theorem equalCharacteristicDirectTargetUniformizer_mul_gamma
    (u : k⟦X⟧ˣ) (j : ℕ) (hj : 0 < j) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaGamma u j =
      PowerSeries.X ^ (Nat.card k ^ j) := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 1 ≤ Nat.card k ^ j :=
    (Nat.one_lt_pow hj.ne' hq).le
  have huinv :
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    rw [← map_mul]
    simp
  rw [equalCharacteristicDirectCompletedTargetUniformizer,
    equalCharacteristicDirectThetaGamma]
  calc
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.X) *
        (PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          PowerSeries.X ^ (Nat.card k ^ j - 1)) =
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (PowerSeries.X ^ (Nat.card k ^ j - 1) * PowerSeries.X) := by
          ring
    _ = PowerSeries.X ^ (Nat.card k ^ j) := by
      rw [huinv, one_mul, ← pow_succ, Nat.sub_add_cancel hpow]

/-- The direct right-hand side
`beta(b) = u⁻¹ (phi(b)-b^q)/T` of the contracting recursion. -/
noncomputable def equalCharacteristicDirectThetaBeta
    (u : k⟦X⟧ˣ) (b : (AlgebraicClosure k)⟦X⟧) :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
      ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
    equalCharacteristicPowerSeriesTail
      (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k)

/-- Clearing the direct beta by `uT` recovers its numerator
`phi(b)-b^q`. -/
theorem equalCharacteristicDirectTargetUniformizer_mul_beta
    (u : k⟦X⟧ˣ) (b : (AlgebraicClosure k)⟦X⟧) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaBeta u b =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k := by
  have huinv :
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    rw [← map_mul]
    simp
  rw [equalCharacteristicDirectCompletedTargetUniformizer,
    equalCharacteristicDirectThetaBeta]
  calc
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.X) *
        (PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          equalCharacteristicPowerSeriesTail
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b -
              b ^ Nat.card k)) =
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (PowerSeries.X * equalCharacteristicPowerSeriesTail
          (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b -
            b ^ Nat.card k)) := by
          ring
    _ = NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k b - b ^ Nat.card k := by
      rw [huinv, one_mul]
      exact thetaBeta_mul_X k b

/-- Coefficients of the direct-orientation additive theta series.  Its
linear coefficient solves `phi(b₀)=u b₀`; the later coefficients are the
actual recursively constructed solutions of the contracting equations. -/
noncomputable def equalCharacteristicDirectThetaCoefficient
    (u : k⟦X⟧ˣ) : ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => equalCharacteristicSemilinearUnit (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  | j + 1 =>
      contractingFrobeniusEquationSolution
        (NT0349CompletedCoefficientFrobenius.coefficientFrobenius k).toRingHom
        (equalCharacteristicDirectThetaGamma u (j + 1))
        (equalCharacteristicDirectThetaBeta u
          (equalCharacteristicDirectThetaCoefficient u j))

/-- The zeroth direct theta coefficient is the semilinear source unit. -/
@[simp]
theorem equalCharacteristicDirectThetaCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaCoefficient u 0 =
      equalCharacteristicSemilinearUnit (u : k⟦X⟧)
        (by
          intro hzero
          have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
          apply hunit.ne_zero
          simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero) :=
  rfl

/-- The direct contracting recursion
`b_(j+1) - gamma_(j+1) phi(b_(j+1)) = beta(b_j)`. -/
theorem equalCharacteristicDirectThetaCoefficient_succ_equation
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectThetaCoefficient u (j + 1) -
        equalCharacteristicDirectThetaGamma u (j + 1) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) =
      equalCharacteristicDirectThetaBeta u
        (equalCharacteristicDirectThetaCoefficient u j) := by
  rw [equalCharacteristicDirectThetaCoefficient]
  have hgamma := equalCharacteristicDirectThetaGamma_constantCoeff u
    (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa [NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius] using
    (contractingFrobeniusEquationSolution_spec
      (NT0349CompletedCoefficientFrobenius.coefficientFrobenius k).toRingHom
      (equalCharacteristicDirectThetaGamma u (j + 1))
      (equalCharacteristicDirectThetaBeta u
        (equalCharacteristicDirectThetaCoefficient u j)) hgamma)

/-- The coefficient comparison obtained after clearing `uT`. -/
theorem equalCharacteristicDirectThetaCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          equalCharacteristicDirectThetaCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
          (equalCharacteristicDirectThetaCoefficient u j) -
        equalCharacteristicDirectThetaCoefficient u j ^ Nat.card k := by
  have hrec := congrArg (fun z : (AlgebraicClosure k)⟦X⟧ ↦
      equalCharacteristicDirectCompletedTargetUniformizer u * z)
    (equalCharacteristicDirectThetaCoefficient_succ_equation u j)
  change equalCharacteristicDirectCompletedTargetUniformizer u *
      (equalCharacteristicDirectThetaCoefficient u (j + 1) -
        equalCharacteristicDirectThetaGamma u (j + 1) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1))) =
      equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaBeta u
          (equalCharacteristicDirectThetaCoefficient u j) at hrec
  rw [mul_sub, ← mul_assoc,
    equalCharacteristicDirectTargetUniformizer_mul_gamma u
      (j + 1) (Nat.zero_lt_succ j),
    equalCharacteristicDirectTargetUniformizer_mul_beta] at hrec
  exact hrec



section Sparse
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (k : Type*) [Field k] [Finite k]
/-- The predicate saying that a degree is one of the additive exponents
`q^j`, where `q = #k`. -/
def IsEqualCharacteristicAdditiveExponent (n : ℕ) : Prop :=
  ∃ j : ℕ, Nat.card k ^ j = n

/-- The unique index of an additive exponent.  It is only used under a proof
that the degree really has the required form. -/
noncomputable def equalCharacteristicAdditiveExponentIndex
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n) : ℕ :=
  Nat.find hn

omit [Field k] [Finite k] in
/-- The chosen additive exponent index realizes `n` as a power of `q`. -/
theorem equalCharacteristicAdditiveExponentIndex_spec
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n) :
    Nat.card k ^ equalCharacteristicAdditiveExponentIndex k n hn = n :=
  Nat.find_spec hn

omit [Field k] [Finite k] in
/-- The selected additive-exponent index is no larger than any index
realizing the same exponent. -/
theorem equalCharacteristicAdditiveExponentIndex_min
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n)
    (j : ℕ) (hj : Nat.card k ^ j = n) :
    equalCharacteristicAdditiveExponentIndex k n hn ≤ j :=
  Nat.find_min' hn hj

/-- The selected additive-exponent index equals every index representing
the same power.  In particular it is independent of the existence proof
used to define it. -/
theorem equalCharacteristicAdditiveExponentIndex_eq_of_pow_eq
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n)
    (j : ℕ) (hj : Nat.card k ^ j = n) :
    equalCharacteristicAdditiveExponentIndex k n hn = j := by
  apply Nat.pow_right_injective
      (Finite.one_lt_card : 2 ≤ Nat.card k)
  exact (equalCharacteristicAdditiveExponentIndex_spec k n hn).trans hj.symm

/-- The chosen index of `q ^ j` is `j`. -/
theorem equalCharacteristicAdditiveExponentIndex_pow (j : ℕ) :
    equalCharacteristicAdditiveExponentIndex k (Nat.card k ^ j) ⟨j, rfl⟩ = j := by
  exact equalCharacteristicAdditiveExponentIndex_eq_of_pow_eq
    k (Nat.card k ^ j) ⟨j, rfl⟩ j rfl

/-- Powers of the cardinality of a nontrivial finite field have unique
exponents. -/
theorem natCard_pow_injective : Function.Injective (Nat.card k ^ ·) :=
  Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card k)

/-- A power of the nontrivial finite-field cardinality is one only at exponent zero. -/
theorem natCard_pow_eq_one_iff (j : ℕ) : Nat.card k ^ j = 1 ↔ j = 0 := by
  rw [← pow_zero (Nat.card k)]
  exact (natCard_pow_injective k).eq_iff

variable {R : Type*} [CommRing R]

/-- The `q`-additive sparse power series attached to a coefficient sequence
`b`: its coefficient at `q^j` is `b_j`, and every other coefficient is zero.
-/
noncomputable def equalCharacteristicQAdditiveSeries (b : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if hn : IsEqualCharacteristicAdditiveExponent k n then
      b (equalCharacteristicAdditiveExponentIndex k n hn)
    else 0

omit [Field k] [Finite k] in
/-- The `n`th coefficient of a `q`-additive series is selected by its power index. -/
theorem equalCharacteristicQAdditiveSeries_coeff
    (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (equalCharacteristicQAdditiveSeries k b) =
      if hn : IsEqualCharacteristicAdditiveExponent k n then
        b (equalCharacteristicAdditiveExponentIndex k n hn)
      else 0 := by
  simp [equalCharacteristicQAdditiveSeries]

/-- The coefficient at exponent `q ^ j` is the prescribed coefficient `b j`. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_coeff_pow
    (b : ℕ → R) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicQAdditiveSeries k b) = b j := by
  rw [equalCharacteristicQAdditiveSeries_coeff]
  split_ifs with h
  · rw [equalCharacteristicAdditiveExponentIndex_pow]
  · exact (h ⟨j, rfl⟩).elim

omit [Field k] [Finite k] in
/-- Coefficients away from powers of `q` vanish in a `q`-additive series. -/
theorem equalCharacteristicQAdditiveSeries_coeff_eq_zero
    (b : ℕ → R) (n : ℕ)
    (hn : ¬ IsEqualCharacteristicAdditiveExponent k n) :
    PowerSeries.coeff n (equalCharacteristicQAdditiveSeries k b) = 0 := by
  rw [equalCharacteristicQAdditiveSeries_coeff]
  simp [hn]

/-- Every `q`-additive series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_constantCoeff
    (b : ℕ → R) :
    PowerSeries.constantCoeff (equalCharacteristicQAdditiveSeries k b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  apply equalCharacteristicQAdditiveSeries_coeff_eq_zero
  rintro ⟨j, hj⟩
  have hpositive : 0 < Nat.card k ^ j := pow_pos Nat.card_pos j
  omega

/-- The linear coefficient of a `q`-additive series is its zeroth parameter. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_coeff_one
    (b : ℕ → R) :
    PowerSeries.coeff 1 (equalCharacteristicQAdditiveSeries k b) = b 0 := by
  simpa using equalCharacteristicQAdditiveSeries_coeff_pow k b 0

variable {S : Type*} [CommRing S]

omit [Field k] [Finite k] in
/-- Mapping the coefficient ring maps a `q`-additive series coefficientwise.
-/
theorem equalCharacteristicQAdditiveSeries_map
    (f : R →+* S) (b : ℕ → R) :
    PowerSeries.map f (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k (fun j ↦ f (b j)) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp

omit [Field k] [Finite k] in
/-- Multiplication by a constant acts coefficientwise on a `q`-additive
series. -/
theorem equalCharacteristicQAdditiveSeries_C_mul
    (a : R) (b : ℕ → R) :
    PowerSeries.C a * equalCharacteristicQAdditiveSeries k b =
      equalCharacteristicQAdditiveSeries k (fun j ↦ a * b j) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp

omit [Field k] [Finite k] in
/-- Addition of `q`-additive series is coefficientwise. -/
theorem equalCharacteristicQAdditiveSeries_add
    (a b : ℕ → R) :
    equalCharacteristicQAdditiveSeries k a +
        equalCharacteristicQAdditiveSeries k b =
      equalCharacteristicQAdditiveSeries k (fun j ↦ a j + b j) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp


end Sparse
/-- The genuine sparse outer theta series for the direct orientation
`T → uT`. -/
noncomputable def equalCharacteristicDirectThetaSeries
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicDirectThetaCoefficient u)

/-- The direct theta coefficient at `q ^ j` is its `j`th recursive coefficient. -/
@[simp]
theorem equalCharacteristicDirectThetaSeries_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicDirectThetaSeries u) =
      equalCharacteristicDirectThetaCoefficient u j :=
  equalCharacteristicQAdditiveSeries_coeff_pow k
    (equalCharacteristicDirectThetaCoefficient u) j

/-- The direct theta series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicDirectThetaSeries_constantCoeff
    (u : k⟦X⟧ˣ) :
    PowerSeries.constantCoeff (equalCharacteristicDirectThetaSeries u) = 0 :=
  equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The direct theta series is valid as a substitution series. -/
theorem equalCharacteristicDirectThetaSeries_hasSubst
    (u : k⟦X⟧ˣ) :
    PowerSeries.HasSubst (equalCharacteristicDirectThetaSeries u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicDirectThetaSeries_constantCoeff u)

/-- Arithmetic Frobenius on every coefficient of the direct theta series. -/
noncomputable def equalCharacteristicDirectThetaSeriesFrobenius
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
    (equalCharacteristicDirectThetaSeries u)

/-- Frobenius of direct theta is the `q`-additive series of Frobenius coefficients. -/
theorem equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaSeriesFrobenius u =
      equalCharacteristicQAdditiveSeries k
        (fun j ↦ NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
          (equalCharacteristicDirectThetaCoefficient u j)) := by
  exact equalCharacteristicQAdditiveSeries_map k
    (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
    (equalCharacteristicDirectThetaCoefficient u)



section GenericComposition
variable (k : Type*) [Field k] [Finite k]
variable {R : Type*} [CommRing R]
section FrobeniusPowers

variable {A : Type w} [CommRing A] [Algebra k A]

/-- In every algebra over the finite field `k`, raising to a `q^j`-th power
is additive.  This is the characteristic-`p` calculation used when composing
additive power series. -/
theorem add_pow_natCard_pow (a b : A) (j : ℕ) :
    (a + b) ^ (Nat.card k ^ j) =
      a ^ (Nat.card k ^ j) + b ^ (Nat.card k ^ j) := by
  let : Fintype k := Fintype.ofFinite k
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      simpa only [FiniteField.coe_frobeniusAlgHom,
        Nat.card_eq_fintype_card] using
        map_add (FiniteField.frobeniusAlgHom k A)
          (a ^ Nat.card k ^ j) (b ^ Nat.card k ^ j)

/-- The `q`-power Frobenius on an algebra over the finite field `k`.  Unlike
the completed-unramified Frobenius used above, this raises the whole algebra
element to its `q`-th power. -/
noncomputable def equalCharacteristicCardFrobenius
    {B : Type w} [CommRing B] [Algebra k B] : B →+* B := by
  letI : Fintype k := Fintype.ofFinite k
  exact (FiniteField.frobeniusAlgHom k B).toRingHom

/-- Cardinal Frobenius raises an element to the finite-field cardinality. -/
theorem equalCharacteristicCardFrobenius_apply
    {B : Type w} [CommRing B] [Algebra k B] (x : B) :
    equalCharacteristicCardFrobenius k x = x ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  simp [equalCharacteristicCardFrobenius, Nat.card_eq_fintype_card]

/-- Frobenius on a power-series algebra is coefficient Frobenius followed by
the exponent expansion `Y ↦ Y^q`. -/
theorem powerSeries_pow_natCard_eq_expand_map_cardFrobenius
    {B : Type w} [CommRing B] [Nontrivial B] [Algebra k B]
    (f : B⟦X⟧) :
    f ^ Nat.card k =
      PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
        (PowerSeries.map (equalCharacteristicCardFrobenius k) f) := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hpchar, n, hp, hcard⟩ := FiniteField.card' k
  let : CharP k p := hpchar
  let : ExpChar k p := ExpChar.prime hp
  let : ExpChar B p :=
    expChar_of_injective_algebraMap (algebraMap k B).injective p
  have hiter :
      iterateFrobenius B p (n : ℕ) =
        equalCharacteristicCardFrobenius k := by
    ext x
    rw [equalCharacteristicCardFrobenius_apply]
    rw [Nat.card_eq_fintype_card, hcard]
    rw [show (iterateFrobenius B p (n : ℕ)) x = x ^ p ^ (n : ℕ) by
      rw [congrFun (coe_iterateFrobenius B p (n : ℕ)) x]
      rw [show (⇑(frobenius B p) : B → B) = fun y ↦ y ^ p by
        funext y
        exact frobenius_def p y]
      exact congrFun (pow_iterate p (n : ℕ)) x]
  have hmain := MvPowerSeries.map_iterateFrobenius_expand
    (R := B) p hp.ne_zero (f : MvPowerSeries Unit B) (n : ℕ)
  rw [hiter] at hmain
  change
    PowerSeries.map (equalCharacteristicCardFrobenius k)
        (PowerSeries.expand (p ^ (n : ℕ))
          (pow_ne_zero (n : ℕ) hp.ne_zero) f) =
      f ^ p ^ (n : ℕ) at hmain
  have hcardNat : Nat.card k = p ^ (n : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hmain' :
      PowerSeries.map (equalCharacteristicCardFrobenius k)
          (PowerSeries.expand (Nat.card k) Nat.card_pos.ne' f) =
        f ^ Nat.card k := by
    simpa only [hcardNat] using hmain
  rw [← hmain']
  exact PowerSeries.map_expand (Nat.card k) Nat.card_pos.ne'
    (equalCharacteristicCardFrobenius k) f

end FrobeniusPowers

/-- Shift of a coefficient sequence induced by `Y ↦ Y^q`. -/
def equalCharacteristicQAdditiveShift (b : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => b j

/-- Expanding exponents by `q` shifts a `q`-additive coefficient sequence by
one place. -/
theorem equalCharacteristicQAdditiveSeries_expand
    (b : ℕ → R) :
    PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveShift b) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    cases j with
    | zero =>
        rw [pow_zero, PowerSeries.coeff_expand,
          equalCharacteristicQAdditiveSeries_coeff_one]
        have hnot : ¬ Nat.card k ∣ 1 := by
          intro h
          have hq : Nat.card k = 1 := Nat.eq_one_of_dvd_one h
          exact (Finite.one_lt_card : 1 < Nat.card k).ne hq.symm
        simp [hnot, equalCharacteristicQAdditiveShift]
    | succ j =>
        rw [equalCharacteristicQAdditiveSeries_coeff_pow]
        change PowerSeries.coeff (Nat.card k ^ (j + 1))
            (PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
              (equalCharacteristicQAdditiveSeries k b)) = b j
        calc
          _ = PowerSeries.coeff (Nat.card k * Nat.card k ^ j)
                (PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
                  (equalCharacteristicQAdditiveSeries k b)) := by
              congr 2
              rw [pow_succ, Nat.mul_comm]
          _ = PowerSeries.coeff (Nat.card k ^ j)
                (equalCharacteristicQAdditiveSeries k b) :=
              PowerSeries.coeff_expand_mul (Nat.card k) Nat.card_pos.ne'
                (equalCharacteristicQAdditiveSeries k b) (Nat.card k ^ j)
          _ = b j := equalCharacteristicQAdditiveSeries_coeff_pow k b j
  · rw [PowerSeries.coeff_expand,
      equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hmexp : ¬ IsEqualCharacteristicAdditiveExponent k m := by
        rintro ⟨j, hj⟩
        apply hn
        refine ⟨j + 1, ?_⟩
        calc
          Nat.card k ^ (j + 1) = Nat.card k * Nat.card k ^ j := by
            rw [pow_succ, Nat.mul_comm]
          _ = Nat.card k * m := by rw [hj]
          _ = n := hm.symm
      have hdiv : n / Nat.card k = m := by
        rw [hm, Nat.mul_div_cancel_left m Nat.card_pos]
      rw [hdiv,
        equalCharacteristicQAdditiveSeries_coeff_eq_zero k b m hmexp]
    · rfl

/-- Taking a `q`-th power shifts the additive series and raises every
coefficient to its `q`-th power. -/
theorem equalCharacteristicQAdditiveSeries_pow_card
    [Nontrivial R] [Algebra k R] (b : ℕ → R) :
    equalCharacteristicQAdditiveSeries k b ^ Nat.card k =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveShift
          (fun j ↦ b j ^ Nat.card k)) := by
  rw [powerSeries_pow_natCard_eq_expand_map_cardFrobenius k,
    equalCharacteristicQAdditiveSeries_map,
    equalCharacteristicQAdditiveSeries_expand]
  congr 2
  funext j
  exact equalCharacteristicCardFrobenius_apply k (b j)

variable {k}

/-- The additive Lubin--Tate series `Y^q + pi Y`, now with coefficients in
the completed maximal-unramified integer ring. -/
noncomputable def equalCharacteristicCompletedLubinTateSeries
    (pi : (AlgebraicClosure k)⟦X⟧) :
    ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  PowerSeries.X ^ Nat.card k + PowerSeries.C pi * PowerSeries.X

/-- The completed Lubin–Tate series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicCompletedLubinTateSeries_constantCoeff
    (pi : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.constantCoeff
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi) = 0 := by
  have hq : Nat.card k ≠ 0 := Nat.card_pos.ne'
  simp [equalCharacteristicCompletedLubinTateSeries, hq]

/-- A Lubin--Tate series has zero constant coefficient and can therefore be
substituted into theta. -/
theorem equalCharacteristicCompletedLubinTateSeries_hasSubst
    (pi : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.HasSubst
      (equalCharacteristicCompletedLubinTateSeries (k := k) pi) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicCompletedLubinTateSeries_constantCoeff pi)

/-- A `q^j`-th power of `Y^q + pi Y` has exactly the two expected additive
monomials. -/
theorem equalCharacteristicCompletedLubinTateSeries_pow_card_pow
    (pi : (AlgebraicClosure k)⟦X⟧) (j : ℕ) :
    equalCharacteristicCompletedLubinTateSeries (k := k) pi ^
        (Nat.card k ^ j) =
      PowerSeries.X ^ (Nat.card k ^ (j + 1)) +
        PowerSeries.C (pi ^ (Nat.card k ^ j)) *
          PowerSeries.X ^ (Nat.card k ^ j) := by
  rw [equalCharacteristicCompletedLubinTateSeries,
    add_pow_natCard_pow k, mul_pow, map_pow]
  congr 1
  rw [← pow_mul, pow_succ, Nat.mul_comm]

/-- Coefficient form of the preceding two-monomial calculation. -/
theorem equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff
    (pi : (AlgebraicClosure k)⟦X⟧) (j n : ℕ) :
    PowerSeries.coeff n
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi ^
          (Nat.card k ^ j)) =
      (if n = Nat.card k ^ (j + 1) then 1 else 0) +
        (if n = Nat.card k ^ j then pi ^ (Nat.card k ^ j) else 0) := by
  rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow]
  simp only [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  split_ifs <;> simp_all

/-- Coefficients obtained by substituting `Y^q + pi Y` into a `q`-additive
series. -/
def equalCharacteristicLubinTateSubstitutionCoefficient
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => b 0 * pi
  | j + 1 => b j + b (j + 1) * pi ^ (Nat.card k ^ (j + 1))

/-- Substitution into an additive series cannot create a non-additive
exponent. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_eq_zero
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧)
    (n : ℕ) (hn : ¬ IsEqualCharacteristicAdditiveExponent k n) :
    PowerSeries.coeff n
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) = 0 := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : IsEqualCharacteristicAdditiveExponent k d
  · obtain ⟨j, rfl⟩ := hd
    rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
    have hnSucc : n ≠ Nat.card k ^ (j + 1) := by
      intro h
      exact hn ⟨j + 1, h.symm⟩
    have hnSelf : n ≠ Nat.card k ^ j := by
      intro h
      exact hn ⟨j, h.symm⟩
    simp [hnSucc, hnSelf]
  · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hd]
    simp

/-- The linear coefficient after substitution is `b_0 pi`. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_one
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.coeff 1
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) = b 0 * pi := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi),
    finsum_eq_single _ 1]
  · rw [equalCharacteristicQAdditiveSeries_coeff_one]
    have hpow : (1 : ℕ) = Nat.card k ^ 0 := by simp
    conv_lhs =>
      rhs
      rw [hpow,
        equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
    have hq : (1 : ℕ) ≠ Nat.card k :=
      ne_of_lt (Finite.one_lt_card : 1 < Nat.card k)
    simp [hq]
  · intro d hd
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨j, rfl⟩ := hde
      rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
      have hj : j ≠ 0 := by
        intro hj
        subst j
        simp at hd
      have hSelf : (1 : ℕ) ≠ Nat.card k ^ j := by
        intro h
        exact hj ((natCard_pow_eq_one_iff k j).1 h.symm)
      have hSucc : (1 : ℕ) ≠ Nat.card k ^ (j + 1) := by
        intro h
        have : j + 1 = 0 :=
          (natCard_pow_eq_one_iff k (j + 1)).1 h.symm
        omega
      simp [hSelf, hSucc]
    · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde]
      simp

/-- At the next additive exponent, substitution receives one contribution
from the preceding `q`-power term and one from the linear term. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_pow_succ
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) (r : ℕ) :
    PowerSeries.coeff (Nat.card k ^ (r + 1))
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) =
      b r + b (r + 1) * pi ^ (Nat.card k ^ (r + 1)) := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi)]
  let F : ℕ → (AlgebraicClosure k)⟦X⟧ := fun d ↦
    PowerSeries.coeff d (equalCharacteristicQAdditiveSeries k b) •
      PowerSeries.coeff (Nat.card k ^ (r + 1))
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi ^ d)
  change ∑ᶠ d : ℕ, F d = _
  have hsupport : Function.support F ⊆
      (({Nat.card k ^ r, Nat.card k ^ (r + 1)} : Finset ℕ) : Set ℕ) := by
    intro d hd
    change F d ≠ 0 at hd
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨j, rfl⟩ := hde
      dsimp only [F] at hd
      rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff] at hd
      by_cases hHigh : Nat.card k ^ (r + 1) = Nat.card k ^ (j + 1)
      · have hrj : r = j := by
          have := natCard_pow_injective k hHigh
          omega
        simp [hrj]
      · by_cases hLow : Nat.card k ^ (r + 1) = Nat.card k ^ j
        · have hj : j = r + 1 :=
            (natCard_pow_injective k hLow).symm
          simp [hj]
        · simp [hHigh, hLow] at hd
    · dsimp only [F] at hd
      rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde] at hd
      simp at hd
  rw [finsum_eq_sum_of_support_subset F hsupport]
  have hne : Nat.card k ^ r ≠ Nat.card k ^ (r + 1) := by
    intro h
    have := natCard_pow_injective k h
    omega
  rw [Finset.sum_pair hne]
  dsimp only [F]
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff,
    equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
  have hSelf : Nat.card k ^ (r + 1) ≠ Nat.card k ^ r := hne.symm
  have hNext : Nat.card k ^ (r + 1) ≠ Nat.card k ^ (r + 1 + 1) := by
    intro h
    have := natCard_pow_injective k h
    omega
  simp [hSelf, hNext]

/-- Formal substitution formula for a `q`-additive series. -/
theorem equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTateSubstitutionCoefficient pi b) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    cases j with
    | zero =>
        rw [pow_zero,
          equalCharacteristicQAdditiveSeries_subst_coeff_one,
          equalCharacteristicQAdditiveSeries_coeff_one]
        rfl
    | succ j =>
        rw [equalCharacteristicQAdditiveSeries_subst_coeff_pow_succ,
          equalCharacteristicQAdditiveSeries_coeff_pow]
        rfl
  · rw [equalCharacteristicQAdditiveSeries_subst_coeff_eq_zero pi b n hn,
      equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn]

/-- Coefficients obtained by applying `Y^q + pi Y` after a `q`-additive
series. -/
def equalCharacteristicLubinTatePostcompositionCoefficient
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => pi * b 0
  | j + 1 => b j ^ Nat.card k + pi * b (j + 1)

/-- Formal postcomposition formula
`(Y^q + pi Y) ∘ (Σ b_j Y^(q^j))`. -/
theorem equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.subst (equalCharacteristicQAdditiveSeries k b)
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTatePostcompositionCoefficient pi b) := by
  have hsubst : PowerSeries.HasSubst
      (equalCharacteristicQAdditiveSeries k b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (equalCharacteristicQAdditiveSeries_constantCoeff k b)
  rw [equalCharacteristicCompletedLubinTateSeries,
    ← PowerSeries.smul_eq_C_mul]
  rw [PowerSeries.subst_add hsubst,
    PowerSeries.subst_pow hsubst,
    PowerSeries.subst_smul hsubst,
    PowerSeries.subst_X hsubst,
    equalCharacteristicQAdditiveSeries_pow_card k,
    PowerSeries.smul_eq_C_mul,
    equalCharacteristicQAdditiveSeries_C_mul,
    equalCharacteristicQAdditiveSeries_add]
  congr 2
  funext j
  cases j <;>
    simp [equalCharacteristicQAdditiveShift,
      equalCharacteristicLubinTatePostcompositionCoefficient]


end GenericComposition
/-- Direct the completed theta-intertwining theorem second identity:
`theta^φ ∘ e_T = e_(uT) ∘ theta`. -/
theorem equalCharacteristicDirectThetaSeries_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicDirectThetaSeriesFrobenius u) =
      PowerSeries.subst (equalCharacteristicDirectThetaSeries u)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  rw [equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicDirectThetaSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicDirectThetaCoefficient_zero,
        equalCharacteristicPowerSeriesFrobenius_semilinearUnit,
        equalCharacteristicDirectCompletedTargetUniformizer]
      ring
  | succ j =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient]
      have h := equalCharacteristicDirectThetaCoefficient_succ_comparison u j
      linear_combination -h


/-- Coefficient form of a direct-orientation Frobenius intertwiner. -/
theorem equalCharacteristicDirectQAdditiveIntertwiner_succ_comparison
    (u : k⟦X⟧ˣ)
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hintertwines :
      PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicQAdditiveSeries k
            (fun i ↦ NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (c i))) =
        PowerSeries.subst (equalCharacteristicQAdditiveSeries k c)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u)))
    (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u * c (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (c (j + 1)) =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (c j) -
        c j ^ Nat.card k := by
  rw [equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
    at hintertwines
  have hcoeff := congrArg
    (PowerSeries.coeff (Nat.card k ^ (j + 1))) hintertwines
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicLubinTateSubstitutionCoefficient,
    equalCharacteristicLubinTatePostcompositionCoefficient] at hcoeff
  linear_combination -hcoeff

/-- Direct-orientation intertwiners with the same linear coefficient are
equal.  At every higher coefficient this is exactly the uniqueness clause of
the contracting Frobenius equation. -/
theorem equalCharacteristicDirectQAdditiveIntertwinerCoefficient_unique
    (u : k⟦X⟧ˣ)
    (c d : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hzero : c 0 = d 0)
    (hc : ∀ j : ℕ,
      equalCharacteristicDirectCompletedTargetUniformizer u * c (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
            NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (c (j + 1)) =
        NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (c j) -
          c j ^ Nat.card k)
    (hd : ∀ j : ℕ,
      equalCharacteristicDirectCompletedTargetUniformizer u * d (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
            NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (d (j + 1)) =
        NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k (d j) -
          d j ^ Nat.card k) :
    c = d := by
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
      have hcj := hc j
      have hdj := hd j
      rw [ih] at hcj
      let delta := c (j + 1) - d (j + 1)
      have hdiff :
          equalCharacteristicDirectCompletedTargetUniformizer u * delta -
              PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
                NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k delta = 0 := by
        dsimp only [delta]
        rw [map_sub]
        linear_combination hcj - hdj
      have hmul :
          equalCharacteristicDirectCompletedTargetUniformizer u *
              (delta - equalCharacteristicDirectThetaGamma u (j + 1) *
                NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k delta) = 0 := by
        rw [mul_sub, ← mul_assoc,
          equalCharacteristicDirectTargetUniformizer_mul_gamma u
            (j + 1) (Nat.zero_lt_succ j)]
        exact hdiff
      have htarget :
          equalCharacteristicDirectCompletedTargetUniformizer u ≠ 0 := by
        rw [equalCharacteristicDirectCompletedTargetUniformizer]
        exact mul_ne_zero
          ((u.isUnit.map
            (PowerSeries.map (algebraMap k (AlgebraicClosure k)))).ne_zero)
          (PowerSeries.X_ne_zero (R := AlgebraicClosure k))
      have hhom :
          delta - equalCharacteristicDirectThetaGamma u (j + 1) *
              NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k delta = 0 := by
        exact mul_left_cancel₀ htarget (by simpa using hmul)
      have hgamma := equalCharacteristicDirectThetaGamma_constantCoeff u
        (j + 1) (Nat.zero_lt_succ j)
      have hunique := existsUnique_contractingFrobeniusEquation
        (NT0349CompletedCoefficientFrobenius.coefficientFrobenius k).toRingHom
        (equalCharacteristicDirectThetaGamma u (j + 1)) 0 hgamma
      have hzeroSolution :
          (0 : (AlgebraicClosure k)⟦X⟧) -
              equalCharacteristicDirectThetaGamma u (j + 1) *
                NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k 0 = 0 := by
        simp
      have hdelta : delta = 0 :=
        hunique.unique hhom hzeroSolution
      exact sub_eq_zero.mp (by simpa only [delta] using hdelta)

theorem NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_map_algebraMap
    (a : k⟦X⟧) :
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) a) =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) a := by
  apply PowerSeries.ext
  intro n
  simp only [NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_coeff,
    PowerSeries.coeff_map]
  letI : Fintype k := Fintype.ofFinite k
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- The target prime `uT` is fixed by arithmetic Frobenius. -/
theorem equalCharacteristicDirectCompletedTargetUniformizer_frobenius
    (u : k⟦X⟧ˣ) :
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
        (equalCharacteristicDirectCompletedTargetUniformizer u) =
      equalCharacteristicDirectCompletedTargetUniformizer u := by
  rw [equalCharacteristicDirectCompletedTargetUniformizer, map_mul,
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_map_algebraMap,
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_X]

/-- Applying Frobenius to theta's coefficient comparison gives the recursion
for the coefficients of `theta^φ`. -/
theorem equalCharacteristicDirectThetaFrobeniusCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
              (equalCharacteristicDirectThetaCoefficient u (j + 1))) =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
          (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u j)) -
        NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u j) ^ Nat.card k := by
  have h := congrArg (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
    (equalCharacteristicDirectThetaCoefficient_succ_comparison u j)
  simpa [map_sub, map_mul, map_pow,
    NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_X,
    equalCharacteristicDirectCompletedTargetUniformizer_frobenius] using h


noncomputable def equalCharacteristicSourceBracketNumerator (a : k⟦X⟧) : k⟦X⟧ :=
  a - a ^ Nat.card k

theorem equalCharacteristicSourceBracketNumerator_constantCoeff (a : k⟦X⟧) :
    PowerSeries.coeff 0 (equalCharacteristicSourceBracketNumerator a) = 0 := by
  letI : Fintype k := Fintype.ofFinite k
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    equalCharacteristicSourceBracketNumerator,
    map_sub, map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

theorem equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
    {R : Type*} [Semiring R] (a : R⟦X⟧) :
    a = PowerSeries.X * equalCharacteristicPowerSeriesTail a +
      PowerSeries.C (PowerSeries.coeff 0 a) := by
  simpa [equalCharacteristicPowerSeriesTail,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      PowerSeries.eq_X_mul_shift_add_const a

/-- After division by `T`, the contracting coefficient in the recurrence for
the coefficients of the standard bracket `[u]`. -/
noncomputable def equalCharacteristicDirectBracketGamma
    (j : ℕ) : k⟦X⟧ :=
  PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index direct bracket gamma terms have zero constant coefficient. -/
theorem equalCharacteristicDirectBracketGamma_constantCoeff
    (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicDirectBracketGamma (k := k) j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicDirectBracketGamma, hpow.ne']

/-- Division of `a-a^q` by the standard prime `T`. -/
noncomputable def equalCharacteristicDirectBracketBeta
    (a : k⟦X⟧) : k⟦X⟧ :=
  equalCharacteristicPowerSeriesTail
    (equalCharacteristicSourceBracketNumerator a)

/-- Additive coefficients of the standard Lubin--Tate endomorphism `[u]`. -/
noncomputable def equalCharacteristicDirectBracketCoefficient
    (u : k⟦X⟧) : ℕ → k⟦X⟧
  | 0 => u
  | j + 1 =>
      contractingFrobeniusEquationSolution (R := k)
        (RingHom.id k)
        (equalCharacteristicDirectBracketGamma (k := k) (j + 1))
        (equalCharacteristicDirectBracketBeta
          (equalCharacteristicDirectBracketCoefficient u j))

omit [Finite k] in
/-- The zeroth direct bracket coefficient is the input power series. -/
@[simp]
theorem equalCharacteristicDirectBracketCoefficient_zero
    (u : k⟦X⟧) :
    equalCharacteristicDirectBracketCoefficient u 0 = u :=
  rfl

/-- Successive direct bracket coefficients satisfy the defining contraction equation. -/
theorem equalCharacteristicDirectBracketCoefficient_succ_equation
    (u : k⟦X⟧) (j : ℕ) :
    equalCharacteristicDirectBracketCoefficient u (j + 1) -
        equalCharacteristicDirectBracketGamma (k := k) (j + 1) *
          equalCharacteristicDirectBracketCoefficient u (j + 1) =
      equalCharacteristicDirectBracketBeta
        (equalCharacteristicDirectBracketCoefficient u j) := by
  rw [equalCharacteristicDirectBracketCoefficient]
  have hgamma := equalCharacteristicDirectBracketGamma_constantCoeff
    (k := k) (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa using
    (contractingFrobeniusEquationSolution_spec (R := k)
      (RingHom.id k)
      (equalCharacteristicDirectBracketGamma (k := k) (j + 1))
      (equalCharacteristicDirectBracketBeta
        (equalCharacteristicDirectBracketCoefficient u j)) hgamma)

/-- Coefficient comparison equivalent to commutation of `[u]` with
`e_T(Y)=Y^q+TY`. -/
theorem equalCharacteristicDirectBracketCoefficient_succ_comparison
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketCoefficient u (j + 1) =
      equalCharacteristicDirectBracketCoefficient u j -
        equalCharacteristicDirectBracketCoefficient u j ^ Nat.card k := by
  let qj := Nat.card k ^ (j + 1)
  let a := equalCharacteristicDirectBracketCoefficient u (j + 1)
  let b := equalCharacteristicDirectBracketCoefficient u j
  have hqj : 1 ≤ qj :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne')
  have hXGamma :
      PowerSeries.X *
          equalCharacteristicDirectBracketGamma (k := k) (j + 1) =
        (PowerSeries.X : k⟦X⟧) ^ qj := by
    rw [equalCharacteristicDirectBracketGamma]
    calc
      PowerSeries.X * (PowerSeries.X : k⟦X⟧) ^ (qj - 1) =
          PowerSeries.X ^ ((qj - 1) + 1) := by
            rw [pow_succ']
      _ = PowerSeries.X ^ qj := by rw [Nat.sub_add_cancel hqj]
  have htail :
      PowerSeries.X *
          equalCharacteristicPowerSeriesTail
            (equalCharacteristicSourceBracketNumerator b) =
        equalCharacteristicSourceBracketNumerator b := by
    have hsplit := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
      (equalCharacteristicSourceBracketNumerator b)
    rw [equalCharacteristicSourceBracketNumerator_constantCoeff] at hsplit
    simpa only [map_zero, add_zero] using hsplit.symm
  have hrec := congrArg
    (fun z : k⟦X⟧ ↦ PowerSeries.X * z)
    (equalCharacteristicDirectBracketCoefficient_succ_equation u j)
  change PowerSeries.X *
      (a - equalCharacteristicDirectBracketGamma (k := k) (j + 1) * a) =
    PowerSeries.X * equalCharacteristicDirectBracketBeta b at hrec
  rw [mul_sub, ← mul_assoc, hXGamma,
    equalCharacteristicDirectBracketBeta, htail] at hrec
  simpa [a, b, qj, equalCharacteristicSourceBracketNumerator] using hrec

/-- The standard Lubin--Tate endomorphism `[u]` over `k[[T]]`. -/
noncomputable def equalCharacteristicDirectBracket
    (u : k⟦X⟧) : (k⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicDirectBracketCoefficient u)

/-- The direct bracket coefficient at `q ^ j` is its `j`th recursive coefficient. -/
@[simp]
theorem equalCharacteristicDirectBracket_coeff_pow
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicDirectBracket u) =
      equalCharacteristicDirectBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The direct bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicDirectBracket_constantCoeff
    (u : k⟦X⟧) :
    PowerSeries.constantCoeff (equalCharacteristicDirectBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The direct bracket is valid as a substitution series. -/
theorem equalCharacteristicDirectBracket_hasSubst
    (u : k⟦X⟧) :
    PowerSeries.HasSubst (equalCharacteristicDirectBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicDirectBracket_constantCoeff u)

/-- Coefficients after extension to the completed maximal unramified integer
ring. -/
noncomputable def equalCharacteristicCompletedDirectBracketCoefficient
    (u : k⟦X⟧) (j : ℕ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
    (equalCharacteristicDirectBracketCoefficient u j)

/-- The standard bracket over the completed maximal unramified integer ring. -/
noncomputable def equalCharacteristicCompletedDirectBracket
    (u : k⟦X⟧) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicCompletedDirectBracketCoefficient u)

/-- The completed direct bracket records its `j`th coefficient at exponent `q ^ j`. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracket_coeff_pow
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicCompletedDirectBracket u) =
      equalCharacteristicCompletedDirectBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The completed direct bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracket_constantCoeff
    (u : k⟦X⟧) :
    PowerSeries.constantCoeff
        (equalCharacteristicCompletedDirectBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The completed direct bracket is valid as a substitution series. -/
theorem equalCharacteristicCompletedDirectBracket_hasSubst
    (u : k⟦X⟧) :
    PowerSeries.HasSubst (equalCharacteristicCompletedDirectBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicCompletedDirectBracket_constantCoeff u)

omit [Finite k] in
/-- The zeroth completed direct coefficient is the scalar extension of the input. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracketCoefficient_zero
    (u : k⟦X⟧) :
    equalCharacteristicCompletedDirectBracketCoefficient u 0 =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) u := by
  simp [equalCharacteristicCompletedDirectBracketCoefficient]

/-- Every coefficient of the standard bracket is defined over `k[[T]]`, so
coefficient Frobenius fixes the bracket. -/
theorem equalCharacteristicCompletedDirectBracket_frobenius
    (u : k⟦X⟧) :
    PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
        (equalCharacteristicCompletedDirectBracket u) =
      equalCharacteristicCompletedDirectBracket u := by
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicQAdditiveSeries_map]
  congr 1
  funext j
  exact NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_map_algebraMap
    (equalCharacteristicDirectBracketCoefficient u j)

/-- The standard coefficient recurrence after extension to the completed
maximal unramified integer ring. -/
theorem equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicCompletedDirectBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicCompletedDirectBracketCoefficient u (j + 1) =
      equalCharacteristicCompletedDirectBracketCoefficient u j -
        equalCharacteristicCompletedDirectBracketCoefficient u j ^ Nat.card k := by
  have h := congrArg
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)))
    (equalCharacteristicDirectBracketCoefficient_succ_comparison u j)
  simpa [equalCharacteristicCompletedDirectBracketCoefficient,
    map_sub, map_mul, map_pow] using h

/-- The standard `[u]` commutes with `e_T(Y)=Y^q+TY`. -/
theorem equalCharacteristicCompletedDirectBracket_commutes
    (u : k⟦X⟧) :
    PowerSeries.subst (equalCharacteristicCompletedDirectBracket u)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicCompletedDirectBracket u) := by
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      simp [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient, mul_comm]
  | succ j =>
      rw [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient]
      have h :=
        equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison
          u j
      linear_combination h


section QAdditiveComposition

variable {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R]

/-- A `q^i`-th power shifts additive exponents by `i`; the coefficient at
`q^n` is zero for `n<i` and otherwise is the `q^i`-th power of the
coefficient at `q^(n-i)`. -/
theorem equalCharacteristicQAdditiveSeries_pow_card_pow
    (a : ℕ → R) (i : ℕ) :
    equalCharacteristicQAdditiveSeries k a ^ (Nat.card k ^ i) =
      equalCharacteristicQAdditiveSeries k (fun n ↦
        if i ≤ n then a (n - i) ^ (Nat.card k ^ i) else 0) := by
  induction i with
  | zero =>
      simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih,
        equalCharacteristicQAdditiveSeries_pow_card]
      congr 1
      funext n
      cases n with
      | zero =>
          simp [equalCharacteristicQAdditiveShift]
      | succ n =>
          by_cases hin : i ≤ n
          · have hisucc : i + 1 ≤ n + 1 := Nat.succ_le_succ hin
            simp [equalCharacteristicQAdditiveShift, hin, hisucc,
              pow_mul]
          · have hisucc : ¬ i + 1 ≤ n + 1 := by omega
            simp [equalCharacteristicQAdditiveShift, hin, hisucc,
              Nat.card_pos.ne']

/-- Coefficient form of the preceding shift formula. -/
theorem equalCharacteristicQAdditiveSeries_pow_card_pow_coeff
    (a : ℕ → R) (i n : ℕ) :
    PowerSeries.coeff (Nat.card k ^ n)
        (equalCharacteristicQAdditiveSeries k a ^ (Nat.card k ^ i)) =
      if i ≤ n then a (n - i) ^ (Nat.card k ^ i) else 0 := by
  rw [equalCharacteristicQAdditiveSeries_pow_card_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow]

/-- The finite convolution of coefficients occurring in the composition
of two `q`-additive series. -/
def equalCharacteristicQAdditiveCompositionCoefficient
    (b a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1),
    b i * a (n - i) ^ (Nat.card k ^ i)

/-- Composition of two `q`-additive series is again `q`-additive, with the
usual finite Frobenius convolution of coefficients. -/
theorem equalCharacteristicQAdditiveSeries_subst_qAdditiveSeries
    (b a : ℕ → R) :
    PowerSeries.subst (equalCharacteristicQAdditiveSeries k a)
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveCompositionCoefficient (k := k) b a) := by
  let A := equalCharacteristicQAdditiveSeries k a
  let B := equalCharacteristicQAdditiveSeries k b
  have hA : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (equalCharacteristicQAdditiveSeries_constantCoeff k a)
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨r, rfl⟩ := hn
    rw [equalCharacteristicQAdditiveSeries_coeff_pow,
      PowerSeries.coeff_subst' hA]
    let F : ℕ → R := fun d ↦
      PowerSeries.coeff d B •
        PowerSeries.coeff (Nat.card k ^ r) (A ^ d)
    change ∑ᶠ d : ℕ, F d = _
    have hsupport : Function.support F ⊆
        (((Finset.range (r + 1)).image (fun i ↦ Nat.card k ^ i) :
          Finset ℕ) : Set ℕ) := by
      intro d hd
      change F d ≠ 0 at hd
      by_cases hde : IsEqualCharacteristicAdditiveExponent k d
      · obtain ⟨i, rfl⟩ := hde
        by_cases hir : i ≤ r
        · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hir), rfl⟩)
        · have hzero :=
            equalCharacteristicQAdditiveSeries_pow_card_pow_coeff
              (k := k) a i r
          simp only [hir, ↓reduceIte] at hzero
          simp [F, A, hzero] at hd
      · have hzero :=
          equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde
        simp [F, B, hzero] at hd
    rw [finsum_eq_sum_of_support_subset F hsupport,
      Finset.sum_image]
    · simp only [F, A, B,
        equalCharacteristicQAdditiveSeries_coeff_pow,
        equalCharacteristicQAdditiveSeries_pow_card_pow_coeff,
        equalCharacteristicQAdditiveCompositionCoefficient]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : i ≤ r := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hir, smul_eq_mul]
    · intro i hi j hj hij
      exact (natCard_pow_injective k hij)
  · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn,
      PowerSeries.coeff_subst' hA,
      finsum_eq_zero_of_forall_eq_zero]
    intro d
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨i, rfl⟩ := hde
      rw [equalCharacteristicQAdditiveSeries_pow_card_pow]
      have hzero := equalCharacteristicQAdditiveSeries_coeff_eq_zero
        k (fun m ↦ if i ≤ m then a (m - i) ^ (Nat.card k ^ i) else 0)
        n hn
      simp [hzero]
    · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde]
      simp

end QAdditiveComposition


/-- Coefficients of the formal composite `theta ∘ [u]`. -/
noncomputable def equalCharacteristicDirectThetaAfterBracketCoefficient
    (u : k⟦X⟧ˣ) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicQAdditiveCompositionCoefficient (k := k)
    (equalCharacteristicDirectThetaCoefficient u)
    (equalCharacteristicCompletedDirectBracketCoefficient (u : k⟦X⟧))

/-- The composite `theta ∘ [u]` written as a sparse `q`-additive series. -/
theorem equalCharacteristicDirectThetaSeries_subst_directBracket
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
        (equalCharacteristicDirectThetaSeries u) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectThetaAfterBracketCoefficient u) := by
  exact equalCharacteristicQAdditiveSeries_subst_qAdditiveSeries
    (k := k) (equalCharacteristicDirectThetaCoefficient u)
    (equalCharacteristicCompletedDirectBracketCoefficient (u : k⟦X⟧))

/-- The linear term of `theta ∘ [u]` is `φ(b₀)`. -/
theorem equalCharacteristicDirectThetaAfterBracketCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaAfterBracketCoefficient u 0 =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u 0) := by
  have hsemi := equalCharacteristicPowerSeriesFrobenius_semilinearUnit
    (k := k) (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  rw [equalCharacteristicDirectThetaCoefficient_zero]
  simpa [equalCharacteristicDirectThetaAfterBracketCoefficient,
    equalCharacteristicQAdditiveCompositionCoefficient,
    equalCharacteristicCompletedDirectBracketCoefficient,
    mul_comm] using hsemi.symm

/-- Since `[u]` is Frobenius-fixed and commutes with `e_T`, the composite
`theta ∘ [u]` satisfies theta's direct Frobenius-intertwining equation. -/
theorem equalCharacteristicDirectThetaSeries_subst_directBracket_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
          (PowerSeries.subst
            (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
            (equalCharacteristicDirectThetaSeries u))) =
      PowerSeries.subst
        (PowerSeries.subst
          (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
          (equalCharacteristicDirectThetaSeries u))
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  let H := equalCharacteristicCompletedDirectBracket (u : k⟦X⟧)
  let E := equalCharacteristicCompletedLubinTateSeries (k := k)
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let Ebar := equalCharacteristicCompletedLubinTateSeries (k := k)
    (equalCharacteristicDirectCompletedTargetUniformizer u)
  let Theta := equalCharacteristicDirectThetaSeries u
  let ThetaF := equalCharacteristicDirectThetaSeriesFrobenius u
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedDirectBracket_hasSubst (u : k⟦X⟧)
  have hE : PowerSeries.HasSubst E :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst
      (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  have hTheta : PowerSeries.HasSubst Theta :=
    equalCharacteristicDirectThetaSeries_hasSubst u
  have hmap :
      PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
          (PowerSeries.subst H Theta) =
        PowerSeries.subst H ThetaF := by
    change (PowerSeries.subst H Theta).map
        (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) = _
    rw [PowerSeries.map_subst hH]
    have hHfixed :
        PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) H = H := by
      simpa only [H] using
        equalCharacteristicCompletedDirectBracket_frobenius (u : k⟦X⟧)
    change MvPowerSeries.map
        (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) H = H at hHfixed
    rw [hHfixed]
    rfl
  change PowerSeries.subst E
      (PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
        (PowerSeries.subst H Theta)) =
    PowerSeries.subst (PowerSeries.subst H Theta) Ebar
  calc
    _ = PowerSeries.subst E (PowerSeries.subst H ThetaF) := by rw [hmap]
    _ = PowerSeries.subst (PowerSeries.subst E H) ThetaF :=
      PowerSeries.subst_comp_subst_apply hH hE ThetaF
    _ = PowerSeries.subst (PowerSeries.subst H E) ThetaF := by
      rw [equalCharacteristicCompletedDirectBracket_commutes (u : k⟦X⟧)]
    _ = PowerSeries.subst H (PowerSeries.subst E ThetaF) :=
      (PowerSeries.subst_comp_subst_apply hE hH ThetaF).symm
    _ = PowerSeries.subst H (PowerSeries.subst Theta Ebar) := by
      rw [equalCharacteristicDirectThetaSeries_intertwines u]
    _ = PowerSeries.subst (PowerSeries.subst H Theta) Ebar :=
      PowerSeries.subst_comp_subst_apply hTheta hH Ebar

/-- Coefficients of `theta ∘ [u]` obey the same direct recursion. -/
theorem equalCharacteristicDirectThetaAfterBracketCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          equalCharacteristicDirectThetaAfterBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
            (equalCharacteristicDirectThetaAfterBracketCoefficient u (j + 1)) =
      NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
          (equalCharacteristicDirectThetaAfterBracketCoefficient u j) -
        equalCharacteristicDirectThetaAfterBracketCoefficient u j ^ Nat.card k := by
  have hintertwines :=
    equalCharacteristicDirectThetaSeries_subst_directBracket_intertwines u
  rw [equalCharacteristicDirectThetaSeries_subst_directBracket,
    equalCharacteristicQAdditiveSeries_map] at hintertwines
  exact equalCharacteristicDirectQAdditiveIntertwiner_succ_comparison
    u (equalCharacteristicDirectThetaAfterBracketCoefficient u)
      hintertwines j

/-- The completed theta-intertwining theorem, first theta identity in the direct orientation:
`theta^φ = theta ∘ [u]`. -/
theorem equalCharacteristicDirectThetaSeriesFrobenius_eq_subst_directBracket
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaSeriesFrobenius u =
      PowerSeries.subst
        (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
        (equalCharacteristicDirectThetaSeries u) := by
  have hcoeff :
      (fun j ↦ NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u j)) =
      equalCharacteristicDirectThetaAfterBracketCoefficient u :=
    equalCharacteristicDirectQAdditiveIntertwinerCoefficient_unique u
      (fun j ↦ NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u j))
      (equalCharacteristicDirectThetaAfterBracketCoefficient u)
      (equalCharacteristicDirectThetaAfterBracketCoefficient_zero u).symm
      (equalCharacteristicDirectThetaFrobeniusCoefficient_succ_comparison u)
      (equalCharacteristicDirectThetaAfterBracketCoefficient_succ_comparison u)
  rw [equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicDirectThetaSeries_subst_directBracket]
  exact congrArg (equalCharacteristicQAdditiveSeries k) hcoeff


/-- The scalar-linear summand `a₀Y`, in sparse additive coordinates. -/
noncomputable def equalCharacteristicDirectBracketScalarCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => PowerSeries.C
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))
  | _ + 1 => 0

/-- Coefficients of `[tail(a)] ∘ e_T`. -/
noncomputable def equalCharacteristicDirectBracketTailCompositionCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicLubinTateSubstitutionCoefficient
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
    (equalCharacteristicCompletedDirectBracketCoefficient
      (equalCharacteristicPowerSeriesTail a))

/-- Coefficients of the recursive candidate
`a₀Y + [tail(a)] ∘ e_T`. -/
noncomputable def equalCharacteristicDirectBracketRecursiveCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  fun j ↦ equalCharacteristicDirectBracketScalarCoefficient a j +
    equalCharacteristicDirectBracketTailCompositionCoefficient a j

private theorem equalCharacteristicDirectBracketScalarSeries_eq
    (a : k⟦X⟧) :
    equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectBracketScalarCoefficient a) =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
        PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    rw [equalCharacteristicQAdditiveSeries_coeff_pow,
      PowerSeries.coeff_C_mul]
    cases j with
    | zero =>
        simp [equalCharacteristicDirectBracketScalarCoefficient]
    | succ j =>
        have hpow : Nat.card k ^ (j + 1) ≠ 1 := by
          intro h
          have := natCard_pow_injective k (h.trans (pow_zero _).symm)
          omega
        rw [equalCharacteristicDirectBracketScalarCoefficient]
        rw [PowerSeries.coeff_X, if_neg hpow]
        simp
  · have hne : n ≠ 1 := by
      intro h
      subst n
      exact hn ⟨0, by simp⟩
    rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn,
      PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_X, if_neg hne]
    simp

/-- The recursive candidate is the sum of its scalar term and the genuine
formal substitution `[tail(a)] ∘ e_T`. -/
theorem equalCharacteristicDirectBracketRecursiveSeries_eq
    (a : k⟦X⟧) :
    equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectBracketRecursiveCoefficient a) =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
          PowerSeries.X +
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicCompletedDirectBracket
            (equalCharacteristicPowerSeriesTail a)) := by
  change equalCharacteristicQAdditiveSeries k
      (fun j ↦ equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) = _
  rw [← equalCharacteristicQAdditiveSeries_add,
    equalCharacteristicDirectBracketScalarSeries_eq]
  congr 1
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
  rfl

/-- Coefficient recurrence read from commutation with `e_T`. -/
theorem equalCharacteristicDirectQAdditiveEndomorphism_succ_comparison
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hcommutes :
      PowerSeries.subst (equalCharacteristicQAdditiveSeries k c)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicQAdditiveSeries k c))
    (j : ℕ) :
    PowerSeries.X * c (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) * c (j + 1) =
      c j - c j ^ Nat.card k := by
  rw [equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
    at hcommutes
  have hcoeff := congrArg
    (PowerSeries.coeff (Nat.card k ^ (j + 1))) hcommutes
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicLubinTatePostcompositionCoefficient,
    equalCharacteristicLubinTateSubstitutionCoefficient] at hcoeff
  linear_combination hcoeff

private theorem equalCharacteristicDirectBracketScalarCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketScalarCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketScalarCoefficient a (j + 1) =
      equalCharacteristicDirectBracketScalarCoefficient a j -
        equalCharacteristicDirectBracketScalarCoefficient a j ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  cases j with
  | zero =>
      simp [equalCharacteristicDirectBracketScalarCoefficient,
        ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  | succ j => simp [equalCharacteristicDirectBracketScalarCoefficient]

private theorem equalCharacteristicDirectBracketTailCompositionSeries_commutes
    (a : k⟦X⟧) :
    PowerSeries.subst
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a))
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a)) := by
  let E := equalCharacteristicCompletedLubinTateSeries (k := k)
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let H := equalCharacteristicCompletedDirectBracket
    (equalCharacteristicPowerSeriesTail a)
  have hE : PowerSeries.HasSubst E :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst
      (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedDirectBracket_hasSubst
      (equalCharacteristicPowerSeriesTail a)
  have hcomp :
      equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a) =
        PowerSeries.subst E H := by
    unfold equalCharacteristicDirectBracketTailCompositionCoefficient
    change equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTateSubstitutionCoefficient
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
          (equalCharacteristicCompletedDirectBracketCoefficient
            (equalCharacteristicPowerSeriesTail a))) =
      PowerSeries.subst E
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicCompletedDirectBracketCoefficient
            (equalCharacteristicPowerSeriesTail a)))
    exact (equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries
      (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
      (equalCharacteristicCompletedDirectBracketCoefficient
        (equalCharacteristicPowerSeriesTail a))).symm
  have hcomm : PowerSeries.subst H E = PowerSeries.subst E H := by
    simpa only [H, E] using
      equalCharacteristicCompletedDirectBracket_commutes
        (equalCharacteristicPowerSeriesTail a)
  rw [hcomp]
  calc
    PowerSeries.subst (PowerSeries.subst E H) E =
        PowerSeries.subst E (PowerSeries.subst H E) :=
      (PowerSeries.subst_comp_subst_apply hH hE E).symm
    _ = PowerSeries.subst E (PowerSeries.subst E H) := by rw [hcomm]

private theorem
    equalCharacteristicDirectBracketTailCompositionCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1) =
      equalCharacteristicDirectBracketTailCompositionCoefficient a j -
        equalCharacteristicDirectBracketTailCompositionCoefficient a j ^
          Nat.card k :=
  equalCharacteristicDirectQAdditiveEndomorphism_succ_comparison
    (equalCharacteristicDirectBracketTailCompositionCoefficient a)
    (equalCharacteristicDirectBracketTailCompositionSeries_commutes a) j

omit [Finite k] in
private theorem equalCharacteristicDirectBracketRecursiveCoefficient_zero
    (a : k⟦X⟧) :
    equalCharacteristicDirectBracketRecursiveCoefficient a 0 =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) a := by
  have hsplit := congrArg
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)))
    (equalCharacteristicPowerSeries_eq_X_mul_tail_add_C a)
  simp only [equalCharacteristicDirectBracketRecursiveCoefficient,
    equalCharacteristicDirectBracketScalarCoefficient,
    equalCharacteristicDirectBracketTailCompositionCoefficient,
    equalCharacteristicLubinTateSubstitutionCoefficient,
    equalCharacteristicCompletedDirectBracketCoefficient_zero]
  simpa [map_add, map_mul, mul_comm, add_comm] using hsplit.symm

private theorem
    equalCharacteristicDirectBracketRecursiveCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketRecursiveCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketRecursiveCoefficient a (j + 1) =
      equalCharacteristicDirectBracketRecursiveCoefficient a j -
        equalCharacteristicDirectBracketRecursiveCoefficient a j ^ Nat.card k := by
  have hs := equalCharacteristicDirectBracketScalarCoefficient_succ_comparison
    (k := k) a j
  have ht :=
    equalCharacteristicDirectBracketTailCompositionCoefficient_succ_comparison
      (k := k) a j
  change PowerSeries.X *
        (equalCharacteristicDirectBracketScalarCoefficient a (j + 1) +
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1)) -
      PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
        (equalCharacteristicDirectBracketScalarCoefficient a (j + 1) +
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1)) =
    (equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) -
      (equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) ^
          Nat.card k
  have hadd :
      (equalCharacteristicDirectBracketScalarCoefficient a j +
          equalCharacteristicDirectBracketTailCompositionCoefficient a j) ^
          Nat.card k =
        equalCharacteristicDirectBracketScalarCoefficient a j ^ Nat.card k +
          equalCharacteristicDirectBracketTailCompositionCoefficient a j ^
            Nat.card k := by
    simpa using add_pow_natCard_pow (k := k)
      (equalCharacteristicDirectBracketScalarCoefficient a j)
      (equalCharacteristicDirectBracketTailCompositionCoefficient a j) 1
  rw [hadd]
  linear_combination hs + ht

/-- Uniqueness of a standard commuting `q`-additive endomorphism from its
linear coefficient. -/
theorem equalCharacteristicCompletedDirectEndomorphismCoefficient_unique
    (c d : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hzero : c 0 = d 0)
    (hc : ∀ j : ℕ,
      PowerSeries.X * c (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) * c (j + 1) =
        c j - c j ^ Nat.card k)
    (hd : ∀ j : ℕ,
      PowerSeries.X * d (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) * d (j + 1) =
        d j - d j ^ Nat.card k) :
    c = d := by
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
      have hcj := hc j
      have hdj := hd j
      rw [ih] at hcj
      let delta := c (j + 1) - d (j + 1)
      have hdiff :
          PowerSeries.X * delta -
              PowerSeries.X ^ (Nat.card k ^ (j + 1)) * delta = 0 := by
        dsimp only [delta]
        linear_combination hcj - hdj
      let qj := Nat.card k ^ (j + 1)
      change PowerSeries.X * delta - PowerSeries.X ^ qj * delta = 0 at hdiff
      let gamma : (AlgebraicClosure k)⟦X⟧ :=
        PowerSeries.X ^ (qj - 1)
      have hq : 1 ≤ qj :=
        Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne')
      have hXGamma : PowerSeries.X * gamma =
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) ^ qj := by
        dsimp only [gamma]
        calc
          PowerSeries.X * PowerSeries.X ^ (qj - 1) =
              PowerSeries.X ^ ((qj - 1) + 1) := by rw [pow_succ']
          _ = _ := by rw [Nat.sub_add_cancel hq]
      have hhom : delta - gamma * delta = 0 := by
        apply PowerSeries.X_mul_injective
        change PowerSeries.X * (delta - gamma * delta) = PowerSeries.X * 0
        rw [mul_sub, ← mul_assoc, hXGamma, mul_zero]
        exact hdiff
      have hgamma : PowerSeries.coeff 0 gamma = 0 := by
        have hcard : 1 < Nat.card k := Finite.one_lt_card
        have hpow : 0 < qj - 1 :=
          Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.zero_lt_succ j).ne' hcard)
        simp [gamma, hpow.ne']
      have hunique := existsUnique_contractingFrobeniusEquation
        (RingHom.id (AlgebraicClosure k)) gamma 0 hgamma
      have hdelta : delta = 0 := hunique.unique (by simpa using hhom) (by simp)
      exact sub_eq_zero.mp (by simpa only [delta] using hdelta)

/-- Formal recursive identity for the standard bracket. -/
theorem equalCharacteristicCompletedDirectBracket_recursion
    (a : k⟦X⟧) :
    equalCharacteristicCompletedDirectBracket a =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
          PowerSeries.X +
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicCompletedDirectBracket
            (equalCharacteristicPowerSeriesTail a)) := by
  have hcoeff :
      equalCharacteristicCompletedDirectBracketCoefficient a =
        equalCharacteristicDirectBracketRecursiveCoefficient a :=
    equalCharacteristicCompletedDirectEndomorphismCoefficient_unique
      (equalCharacteristicCompletedDirectBracketCoefficient a)
      (equalCharacteristicDirectBracketRecursiveCoefficient a)
      (equalCharacteristicDirectBracketRecursiveCoefficient_zero a).symm
      (equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison a)
      (equalCharacteristicDirectBracketRecursiveCoefficient_succ_comparison a)
  rw [equalCharacteristicCompletedDirectBracket,
    ← equalCharacteristicDirectBracketRecursiveSeries_eq]
  exact congrArg (equalCharacteristicQAdditiveSeries k) hcoeff


end EqualCharacteristic
end LubinTate

namespace NT0349CompletedAnalytic
noncomputable section
open scoped LaurentSeries NNReal PowerSeries PowerSeries.WithPiTopology Topology Valued WithZero
variable (k : Type*) [Field k] [Finite k]
open NT0349CompletedActualGeneration

omit [Finite k] in
private theorem baseValuationIsNontrivial :
    (Valued.v : Valuation (Base k) ℤᵐ⁰).IsNontrivial := by
  let x : Base k := HahnSeries.single 1 1
  have hxv : (Valued.v : Valuation (Base k) ℤᵐ⁰) x =
      WithZero.exp (-1 : ℤ) := by
    change (Valued.v : Valuation (AlgebraicClosure k)⸨X⸩ ℤᵐ⁰)
      (HahnSeries.single 1 1) = WithZero.exp (-1 : ℤ)
    simpa using LaurentSeries.valuation_X_pow (AlgebraicClosure k) 1
  apply (Valuation.isNontrivial_iff_exists_lt_one
    (Valued.v : Valuation (Base k) ℤᵐ⁰)).2
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hzero : (Valued.v : Valuation (Base k) ℤᵐ⁰) x = 0 := by
      rw [hx, map_zero]
    rw [hxv] at hzero
    exact WithZero.exp_ne_zero hzero
  · rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

private noncomputable instance :
    (Valued.v : Valuation (Base k) ℤᵐ⁰).IsNontrivial :=
  baseValuationIsNontrivial k

private noncomputable instance :
    IsCyclic (MonoidWithZeroHom.valueGroup
      (Valued.v : Valuation (Base k) ℤᵐ⁰)) := by
  let v : Valuation (Base k) ℤᵐ⁰ := Valued.v
  have hv : Function.Surjective v := LaurentSeries.valuation_surjective _
  have htop : MonoidWithZeroHom.valueGroup v = ⊤ := by
    apply (Subgroup.eq_top_iff' _).2
    intro y
    apply MonoidWithZeroHom.mem_valueGroup
    exact hv y.1
  rw [htop]
  infer_instance

private noncomputable instance :
    (Valued.v : Valuation (Base k) ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1:ℝ≥0) < 2)

@[reducible] noncomputable def baseNormedField : NontriviallyNormedField (Base k) :=
  Valued.toNontriviallyNormedField (L := Base k) (Γ₀ := ℤᵐ⁰)

private noncomputable instance : NontriviallyNormedField (Base k) :=
  baseNormedField k

@[reducible] noncomputable def levelNormedField (n : ℕ) :
    NontriviallyNormedField (NT0349CompletedActualGeneration.Level k n) :=
  spectralNorm.nontriviallyNormedField (Base k) (NT0349CompletedActualGeneration.Level k n)

private noncomputable instance (n : ℕ) : NontriviallyNormedField (NT0349CompletedActualGeneration.Level k n) :=
  levelNormedField k n

private noncomputable instance (n : ℕ) : CompleteSpace (NT0349CompletedActualGeneration.Level k n) :=
  spectralNorm.completeSpace (Base k) (NT0349CompletedActualGeneration.Level k n)


private noncomputable instance (n : ℕ) : IsUltrametricDist (NT0349CompletedActualGeneration.Level k n) :=
  ⟨fun x y z => by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    rw [← sub_add_sub_cancel x y z]
    exact isNonarchimedean_spectralNorm
      (K := Base k) (L := Level k n) (x - y) (y - z)⟩

private theorem baseFrobenius_valuation
    (x : Base k) :
    (Valued.v : Valuation (Base k) ℤᵐ⁰)
      (NT0349CompletedLaurentFrobenius.frobenius k x) =
        (Valued.v : Valuation (Base k) ℤᵐ⁰) x := by
  apply le_antisymm
  · by_cases hx : x = 0
    · simp [hx]
    have hxval : (Valued.v : Valuation (Base k) ℤᵐ⁰) x ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (Base k) ℤᵐ⁰)).2 hx
    apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
      (AlgebraicClosure k) hxval).2
    intro m hm
    have hcoeff :=
      (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
        (AlgebraicClosure k) hxval).1
        (le_refl ((Valued.v : Valuation (Base k) ℤᵐ⁰) x)) m hm
    rw [NT0349CompletedLaurentFrobenius.frobenius_coeff, hcoeff]
    exact zero_pow Nat.card_pos.ne'
  · by_cases hx : x = 0
    · simp [hx]
    have hfxne : NT0349CompletedLaurentFrobenius.frobenius k x ≠ 0 :=
      by simpa using (NT0349CompletedLaurentFrobenius.frobenius k).injective.ne hx
    have hfxval :
        (Valued.v : Valuation (Base k) ℤᵐ⁰)
          (NT0349CompletedLaurentFrobenius.frobenius k x) ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (Base k) ℤᵐ⁰)).2 hfxne
    apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
      (AlgebraicClosure k) hfxval).2
    intro m hm
    have hcoeff :=
      (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
        (AlgebraicClosure k) hfxval).1
        (le_refl ((Valued.v : Valuation (Base k) ℤᵐ⁰)
          (NT0349CompletedLaurentFrobenius.frobenius k x))) m hm
    rw [NT0349CompletedLaurentFrobenius.frobenius_coeff] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff

private theorem baseFrobenius_norm (x : Base k) :
    ‖NT0349CompletedLaurentFrobenius.frobenius k x‖ = ‖x‖ := by
  simp only [Valued.toNormedField.norm_def]
  apply congrArg (fun z =>
    ((Valuation.RankOne.hom
      (Valued.v : Valuation (Base k) ℤᵐ⁰) z : ℝ≥0) : ℝ))
  exact ((Valued.v : Valuation (Base k) ℤᵐ⁰).restrict_inj).mpr
    (baseFrobenius_valuation k x)

omit [Finite k] in
noncomputable def frobeniusPullbackAlgebraNorm (n : ℕ)
    (a : (PowerSeries k)ˣ) : AlgebraNorm (Base k) (NT0349CompletedActualGeneration.Level k n) where
  toFun x := ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a x‖
  map_zero' := by simp
  add_le' x y := by
    rw [map_add]
    exact norm_add_le _ _
  neg' x := by simp
  mul_le' x y := by rw [map_mul, norm_mul]
  eq_zero_of_map_eq_zero' x hx := by
    apply (NT0349CompletedActualGeneration.completedFrobeniusLift k n a).injective
    rw [map_zero]
    exact norm_eq_zero.mp hx
  smul' b x := by
    rw [Algebra.smul_def, map_mul,
      NT0349CompletedActualGeneration.completedFrobeniusLift_base,
      norm_mul]
    congr 1
    change spectralNorm (Base k) (NT0349CompletedActualGeneration.Level k n)
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
        (NT0349CompletedLaurentFrobenius.frobenius k b)) = ‖b‖
    rw [spectralNorm_extends, baseFrobenius_norm]

private theorem frobeniusPullbackAlgebraNorm_isPowMul (n : ℕ)
    (a : (PowerSeries k)ˣ) :
    IsPowMul (frobeniusPullbackAlgebraNorm k n a) := by
  intro x m _hm
  change ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a (x ^ m)‖ =
    ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a x‖ ^ m
  rw [map_pow, norm_pow]

private theorem frobeniusLift_norm (n : ℕ) (a : (PowerSeries k)ˣ)
    (x : Level k n) :
    ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a x‖ = ‖x‖ := by
  have h := DFunLike.congr_fun
    (spectralNorm_unique (frobeniusPullbackAlgebraNorm_isPowMul k n a)) x
  exact h

private theorem baseParameter_norm_lt_one : ‖NT0349CompletedActualGeneration.t k‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have hxv :
      (Valued.v : Valuation (Base k) ℤᵐ⁰)
        (NT0349CompletedActualGeneration.t k) = WithZero.exp (-1 : ℤ) := by
    change (Valued.v : Valuation (AlgebraicClosure k)⸨X⸩ ℤᵐ⁰)
      (HahnSeries.single 1 1) = WithZero.exp (-1 : ℤ)
    simpa using LaurentSeries.valuation_X_pow (AlgebraicClosure k) 1
  rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem levelParameter_norm_lt_one (n : ℕ) :
    ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k)‖ < 1 := by
  change spectralNorm (Base k) (NT0349CompletedActualGeneration.Level k n)
    (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k)) < 1
  rw [spectralNorm_extends]
  exact baseParameter_norm_lt_one k


private theorem levelIterate_norm_of_one_le (n i : ℕ)
    (x : Level k n) (hx : 1 ≤ ‖x‖) :
    ‖NT0349CompletedActualGeneration.levelIterate k n i x‖ =
      ‖x‖ ^ (Nat.card k ^ i) := by
  induction i with
  | zero => simp [NT0349CompletedActualGeneration.levelIterate]
  | succ i ih =>
      let y := NT0349CompletedActualGeneration.levelIterate k n i x
      have hy : 1 ≤ ‖y‖ := by
        rw [ih]
        exact one_le_pow₀ hx
      have hypos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
      have hq : 1 < Nat.card k := Finite.one_lt_card
      have hself : ‖y‖ ≤ ‖y‖ ^ Nat.card k := by
        calc
          ‖y‖ = 1 * ‖y‖ := (one_mul _).symm
          _ ≤ ‖y‖ ^ (Nat.card k - 1) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hy) (norm_nonneg y)
          _ = ‖y‖ ^ Nat.card k := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hterm :
          ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
            (NT0349CompletedActualGeneration.t k) * y‖ <
            ‖y ^ Nat.card k‖ := by
        rw [norm_mul, norm_pow]
        calc
          _ < 1 * ‖y‖ :=
            mul_lt_mul_of_pos_right (levelParameter_norm_lt_one k n) hypos
          _ = ‖y‖ := one_mul _
          _ ≤ ‖y‖ ^ Nat.card k := hself
      change ‖y ^ Nat.card k + algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
        (NT0349CompletedActualGeneration.t k) * y‖ = _
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (ne_of_gt hterm), max_eq_left hterm.le, norm_pow, ih, ← pow_mul]
      rw [pow_succ]

private theorem root_norm_lt_one (n : ℕ) :
    ‖NT0349CompletedActualGeneration.root k n‖ < 1 := by
  by_contra hnot
  have hrootge : 1 ≤ ‖NT0349CompletedActualGeneration.root k n‖ :=
    le_of_not_gt hnot
  let z : Level k n :=
    NT0349CompletedActualGeneration.levelIterate k n n
      (NT0349CompletedActualGeneration.root k n)
  have hznorm : ‖z‖ =
      ‖NT0349CompletedActualGeneration.root k n‖ ^ (Nat.card k ^ n) :=
    levelIterate_norm_of_one_le k n n _ hrootge
  have hzge : 1 ≤ ‖z‖ := by
    rw [hznorm]
    exact one_le_pow₀ hrootge
  have hzpowge : 1 ≤ ‖z ^ (Nat.card k - 1)‖ := by
    rw [norm_pow]
    exact one_le_pow₀ hzge
  have heq := NT0349CompletedActualGeneration.root_equation_iterate k n
  change z ^ (Nat.card k - 1) +
      algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k) = 0 at heq
  have hnormeq : ‖z ^ (Nat.card k - 1)‖ =
      ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k)‖ := by
    rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
  rw [hnormeq] at hzpowge
  exact (not_le_of_gt (levelParameter_norm_lt_one k n)) hzpowge


private noncomputable instance (n : ℕ) : Valued (NT0349CompletedActualGeneration.Level k n) ℝ≥0 :=
  NormedField.toValued (K := Level k n)

noncomputable def rootInteger (n : ℕ) : Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  ⟨NT0349CompletedActualGeneration.root k n, by
    change ‖NT0349CompletedActualGeneration.root k n‖₊ ≤ 1
    exact_mod_cast (root_norm_lt_one k n).le⟩

@[simp] theorem rootInteger_coe (n : ℕ) :
    ((rootInteger k n : Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedActualGeneration.root k n := rfl

private theorem rootInteger_hasEval (n : ℕ) :
    PowerSeries.HasEval (rootInteger k n) := by
  change Filter.Tendsto (fun i : ℕ => rootInteger k n ^ i)
    Filter.atTop (nhds 0)
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  change ‖NT0349CompletedActualGeneration.root k n‖ < 1
  exact root_norm_lt_one k n


noncomputable def powerSeriesToBaseInteger :
    (AlgebraicClosure k)⟦X⟧ →+* Valued.integer (Base k) where
  toFun f := ⟨(f : Base k),
    (LaurentSeries.val_le_one_iff_eq_coe (AlgebraicClosure k) (f : Base k)).2
      ⟨f, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

noncomputable def baseIntegerToLevel (n : ℕ) :
    Valued.integer (Base k) →+* Valued.integer (NT0349CompletedActualGeneration.Level k n) where
  toFun x := ⟨algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) x, by
    change ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (x : Base k)‖₊ ≤ 1
    exact_mod_cast (show ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (x : Base k)‖ ≤ 1 by
      change spectralNorm (Base k) (NT0349CompletedActualGeneration.Level k n)
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (x : Base k)) ≤ 1
      rw [spectralNorm_extends, Valued.toNormedField.norm_le_one_iff]
      exact x.property)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

noncomputable def coefficientHom (n : ℕ) :
    (AlgebraicClosure k)⟦X⟧ →+* Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  (baseIntegerToLevel k n).comp (powerSeriesToBaseInteger k)


private theorem valuedInteger_hasBasis_ltIdeal
    {L : Type*} {Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] [Valued L Γ] :
    (𝓝 (0 : Valued.integer L)).HasBasis
      (fun _ : (MonoidWithZeroHom.ValueGroup₀
        ((Valued.v : Valuation L Γ) : L →*₀ Γ))ˣ => True)
      (fun γ => (Valuation.ltIdeal (Valued.v : Valuation L Γ)
        (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := ((Valued.v : Valuation L Γ) : L →*₀ Γ))) γ) :
        Set (Valued.integer L))) := by
  rw [nhds_subtype]
  refine ((Valued.hasBasis_nhds_zero L Γ).comap
    ((↑) : Valued.integer L → L)).congr (fun _ => Iff.rfl) ?_
  intro γ _
  ext x
  change (Valued.v : Valuation L Γ).restrict x < (γ.1 :
      MonoidWithZeroHom.ValueGroup₀
        ((Valued.v : Valuation L Γ) : L →*₀ Γ)) ↔
    (Valued.v : Valuation L Γ) (x : L) <
      ((Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (Valued.v : Valuation L Γ))) γ : Γˣ) : Γ)
  rw [Valuation.restrict_lt_iff_lt_embedding]
  simp

private noncomputable instance (n : ℕ) :
    IsLinearTopology (Valued.integer (NT0349CompletedActualGeneration.Level k n))
      (Valued.integer (NT0349CompletedActualGeneration.Level k n)) :=
  IsLinearTopology.mk_of_hasBasis _
    (valuedInteger_hasBasis_ltIdeal (L := Level k n))

private noncomputable instance (n : ℕ) :
    CompleteSpace (Valued.integer (NT0349CompletedActualGeneration.Level k n)) :=
  (Valued.isClosed_integer (NT0349CompletedActualGeneration.Level k n)).completeSpace_coe

private noncomputable instance (n : ℕ) :
    IsUniformAddGroup (Valued.integer (NT0349CompletedActualGeneration.Level k n)) :=
  (Valued.integer (NT0349CompletedActualGeneration.Level k n)).toAddSubgroup.isUniformAddGroup

private noncomputable instance :
    UniformSpace ((AlgebraicClosure k)⟦X⟧) := ⊥

omit [Finite k] in
private theorem coefficientHom_continuous (n : ℕ) :
    Continuous (coefficientHom k n) :=
  continuous_of_discreteTopology

private noncomputable instance (n : ℕ) :
    Algebra ((AlgebraicClosure k)⟦X⟧)
      (Valued.integer (NT0349CompletedActualGeneration.Level k n)) :=
  (coefficientHom k n).toAlgebra

noncomputable def evaluation (n : ℕ)
    (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) (hx : PowerSeries.HasEval x) :
    ((AlgebraicClosure k)⟦X⟧)⟦X⟧ →+*
      Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  PowerSeries.eval₂Hom (coefficientHom_continuous k n) hx

omit [Finite k] in
@[simp] theorem evaluation_X (n : ℕ)
    (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) (hx : PowerSeries.HasEval x) :
    evaluation k n x hx PowerSeries.X = x := by
  rw [evaluation, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]



private theorem baseFrobenius_powerSeries (f : (AlgebraicClosure k)⟦X⟧) :
    NT0349CompletedLaurentFrobenius.frobenius k (f : Base k) =
      ((NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k f) : Base k) := by
  ext m
  rw [NT0349CompletedLaurentFrobenius.frobenius_coeff]
  cases m with
  | ofNat i =>
      simpa only [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries,
        NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_coeff]
  | negSucc i =>
      have hneg (g : (AlgebraicClosure k)⟦X⟧) :
          ((g : Base k).coeff (Int.negSucc i)) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply,
          HahnSeries.embDomain_notin_range]
        simp
      rw [hneg f,
        hneg (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k f),
        zero_pow Nat.card_pos.ne']

noncomputable def integerFrobeniusLift (n : ℕ) (a : (PowerSeries k)ˣ) :
    Valued.integer (NT0349CompletedActualGeneration.Level k n) →+* Valued.integer (NT0349CompletedActualGeneration.Level k n) where
  toFun x := ⟨NT0349CompletedActualGeneration.completedFrobeniusLift k n a x, by
    change ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a
      (x : Level k n)‖₊ ≤ 1
    exact_mod_cast (show ‖NT0349CompletedActualGeneration.completedFrobeniusLift k n a
      (x : Level k n)‖ ≤ 1 by
      rw [frobeniusLift_norm]
      exact_mod_cast x.property)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] private theorem integerFrobeniusLift_coe (n : ℕ)
    (a : (PowerSeries k)ˣ) (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) :
    ((integerFrobeniusLift k n a x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedActualGeneration.completedFrobeniusLift k n a
        (x : Level k n) := rfl

private theorem integerFrobeniusLift_coefficientHom (n : ℕ)
    (a : (PowerSeries k)ˣ) (f : (AlgebraicClosure k)⟦X⟧) :
    integerFrobeniusLift k n a (coefficientHom k n f) =
      coefficientHom k n
        (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k f) := by
  apply Subtype.ext
  change NT0349CompletedActualGeneration.completedFrobeniusLift k n a
      (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (f : Base k)) =
    algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
      ((NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k f) : Base k)
  rw [NT0349CompletedActualGeneration.completedFrobeniusLift_base,
    NT0349CompletedActualGeneration.completedFrobenius,
    baseFrobenius_powerSeries]

private theorem integerFrobeniusLift_continuous (n : ℕ)
    (a : (PowerSeries k)ˣ) :
    Continuous (integerFrobeniusLift k n a) := by
  have hi : Isometry (NT0349CompletedActualGeneration.completedFrobeniusLift k n a) :=
    AddMonoidHomClass.isometry_of_norm _ (frobeniusLift_norm k n a)
  exact (hi.continuous.comp continuous_subtype_val).subtype_mk _

private theorem integerFrobeniusLift_hasEval (n : ℕ)
    (a : (PowerSeries k)ˣ) (x : Valued.integer (NT0349CompletedActualGeneration.Level k n))
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval (integerFrobeniusLift k n a x) := by
  change Filter.Tendsto
    (fun m : ℕ => (integerFrobeniusLift k n a x) ^ m)
    Filter.atTop (nhds 0)
  have h := ((integerFrobeniusLift_continuous k n a).tendsto 0).comp hx
  have hpow :
      (fun m : ℕ => (integerFrobeniusLift k n a x) ^ m) =
        (integerFrobeniusLift k n a) ∘ (fun m : ℕ => x ^ m) := by
    funext m
    exact (map_pow (integerFrobeniusLift k n a) x m).symm
  rw [hpow]
  simpa only [map_zero] using h

private theorem integerFrobeniusLift_evaluation (n : ℕ)
    (a : (PowerSeries k)ˣ) (x : Valued.integer (NT0349CompletedActualGeneration.Level k n))
    (hx : PowerSeries.HasEval x)
    (f : ((AlgebraicClosure k)⟦X⟧)⟦X⟧) :
    integerFrobeniusLift k n a (evaluation k n x hx f) =
      evaluation k n (integerFrobeniusLift k n a x)
        (integerFrobeniusLift_hasEval k n a x hx)
        (PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) f) := by
  have hsource : HasSum
      (fun m : ℕ => coefficientHom k n (PowerSeries.coeff m f) * x ^ m)
      (evaluation k n x hx f) := by
    rw [evaluation, PowerSeries.coe_eval₂Hom]
    exact PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n) hx f
  have hmapped := hsource.map (integerFrobeniusLift k n a)
    (integerFrobeniusLift_continuous k n a)
  have hmapped' : HasSum
      (fun m : ℕ => coefficientHom k n
        (PowerSeries.coeff m
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) f)) *
        (integerFrobeniusLift k n a x) ^ m)
      (integerFrobeniusLift k n a (evaluation k n x hx f)) := by
    convert hmapped using 1
    funext m
    simp only [Function.comp_apply, map_mul, map_pow,
      PowerSeries.coeff_map, integerFrobeniusLift_coefficientHom]
  apply HasSum.unique hmapped'
  rw [evaluation, PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n)
    (integerFrobeniusLift_hasEval k n a x hx)
    (PowerSeries.map
      (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) f)

@[simp] theorem evaluation_C (n : ℕ)
    (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) (hx : PowerSeries.HasEval x)
    (f : (AlgebraicClosure k)⟦X⟧) :
    evaluation k n x hx (PowerSeries.C f) = coefficientHom k n f := by
  rw [evaluation, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

private theorem coefficientHom_C_base (n : ℕ) (c : k) :
    ((coefficientHom k n
      (PowerSeries.C (algebraMap k (AlgebraicClosure k) c)) :
      Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedActualGeneration.coefficientHom k n c := by
  change algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
      ((PowerSeries.C (algebraMap k (AlgebraicClosure k) c) :
        (AlgebraicClosure k)⟦X⟧) : Base k) = _
  simp only [NT0349CompletedActualGeneration.coefficientHom, RingHom.comp_apply]
  congr 1

private theorem evaluation_hasEval_of_hasSubst (n : ℕ)
    (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) (hx : PowerSeries.HasEval x)
    (f : ((AlgebraicClosure k)⟦X⟧)⟦X⟧)
    (hf : PowerSeries.HasSubst f) :
    PowerSeries.HasEval (evaluation k n x hx f) := by
  exact hf.hasEval.map (φ := evaluation k n x hx) (by
    rw [evaluation, PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ (coefficientHom_continuous k n) hx)

private theorem evaluation_subst (n : ℕ)
    (x : Valued.integer (NT0349CompletedActualGeneration.Level k n)) (hx : PowerSeries.HasEval x)
    (a f : ((AlgebraicClosure k)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a)
    (haEval : PowerSeries.HasEval (evaluation k n x hx a)) :
    evaluation k n x hx (PowerSeries.subst a f) =
      evaluation k n (evaluation k n x hx a) haEval f := by
  let R := (AlgebraicClosure k)⟦X⟧
  let S := Valued.integer (NT0349CompletedActualGeneration.Level k n)
  simp only [evaluation, PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap R S) x (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap R S)
      (PowerSeries.eval₂ (algebraMap R S) x a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst, Function.const_apply] using
    (MvPowerSeries.eval₂_subst
      (R := R) (S := R) (T := S)
      (a := fun _ : Unit => a) ha.const
      (PowerSeries.hasEval hx) f)

private theorem evaluation_eq_of_point_eq (n : ℕ)
    (x y : Valued.integer (NT0349CompletedActualGeneration.Level k n))
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) :
    evaluation k n x hx = evaluation k n y hy := by
  apply RingHom.ext
  intro f
  simp only [evaluation, PowerSeries.coe_eval₂Hom]
  exact congrArg (fun z => PowerSeries.eval₂ (coefficientHom k n) z f) hxy

noncomputable def bracketValue (n : ℕ) (a : PowerSeries k) :
    Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  evaluation k n (rootInteger k n) (rootInteger_hasEval k n)
    (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a)

private theorem levelIterate_succ_point (n i : ℕ) (x : Level k n) :
    NT0349CompletedActualGeneration.levelIterate k n (i + 1) x =
      NT0349CompletedActualGeneration.levelIterate k n 1
        (NT0349CompletedActualGeneration.levelIterate k n i x) := by
  change (NT0349CompletedActualGeneration.levelIterate k n i x) ^ Nat.card k +
      algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k) *
        NT0349CompletedActualGeneration.levelIterate k n i x = _
  rfl

private theorem iterate_norm_lt_one (n i : ℕ) :
    ‖NT0349CompletedActualGeneration.levelIterate k n i
      (NT0349CompletedActualGeneration.root k n)‖ < 1 := by
  induction i with
  | zero => exact root_norm_lt_one k n
  | succ i ih =>
      rw [levelIterate_succ_point]
      change ‖(NT0349CompletedActualGeneration.levelIterate k n i
          (NT0349CompletedActualGeneration.root k n)) ^ Nat.card k +
        algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k) *
          NT0349CompletedActualGeneration.levelIterate k n i
            (NT0349CompletedActualGeneration.root k n)‖ < 1
      apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      apply max_lt
      · rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ih Nat.card_pos.ne'
      · rw [norm_mul]
        have hle : ‖algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n)
            (NT0349CompletedActualGeneration.t k)‖ ≤ 1 :=
          (levelParameter_norm_lt_one k n).le
        calc
          _ ≤ 1 * ‖NT0349CompletedActualGeneration.levelIterate k n i
                (NT0349CompletedActualGeneration.root k n)‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < 1 := by simpa using ih

noncomputable def iterateInteger (n i : ℕ) : Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  ⟨NT0349CompletedActualGeneration.levelIterate k n i
      (NT0349CompletedActualGeneration.root k n), by
    change ‖NT0349CompletedActualGeneration.levelIterate k n i
      (NT0349CompletedActualGeneration.root k n)‖₊ ≤ 1
    exact_mod_cast (iterate_norm_lt_one k n i).le⟩

private theorem iterateInteger_hasEval (n i : ℕ) :
    PowerSeries.HasEval (iterateInteger k n i) := by
  change Filter.Tendsto (fun m : ℕ => iterateInteger k n i ^ m)
    Filter.atTop (nhds 0)
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  change ‖NT0349CompletedActualGeneration.levelIterate k n i
    (NT0349CompletedActualGeneration.root k n)‖ < 1
  exact iterate_norm_lt_one k n i

private theorem evaluation_source_step (n i : ℕ) :
    evaluation k n (iterateInteger k n i) (iterateInteger_hasEval k n i)
      (LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries
        (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      iterateInteger k n (i + 1) := by
  apply Subtype.ext
  simp only [LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries,
    map_add, map_mul, map_pow, evaluation_X, evaluation_C]
  change (NT0349CompletedActualGeneration.levelIterate k n i
      (NT0349CompletedActualGeneration.root k n)) ^ Nat.card k +
      algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) *
        NT0349CompletedActualGeneration.levelIterate k n i
          (NT0349CompletedActualGeneration.root k n) = _
  have hX : ((PowerSeries.X : (AlgebraicClosure k)⟦X⟧) : Base k) =
      NT0349CompletedActualGeneration.t k := by
    simp [NT0349CompletedActualGeneration.t, HahnSeries.ofPowerSeries_X]
  rw [hX]
  exact (levelIterate_succ_point k n i _).symm

private theorem bracketValue_recursion (n i : ℕ) (a : PowerSeries k) :
    ((evaluation k n (iterateInteger k n i) (iterateInteger_hasEval k n i)
      (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a) :
      Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedActualGeneration.coefficientHom k n
          (PowerSeries.coeff 0 a) *
        NT0349CompletedActualGeneration.levelIterate k n i
          (NT0349CompletedActualGeneration.root k n) +
      ((evaluation k n (iterateInteger k n (i + 1))
          (iterateInteger_hasEval k n (i + 1))
          (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket
            (LubinTate.EqualCharacteristic.equalCharacteristicPowerSeriesTail a)) :
          Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) := by
  let x := iterateInteger k n i
  let hx := iterateInteger_hasEval k n i
  let E := LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries
    (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let H := LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket
    (LubinTate.EqualCharacteristic.equalCharacteristicPowerSeriesTail a)
  have hE : PowerSeries.HasSubst E :=
    LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries_hasSubst _
  have hEeval : PowerSeries.HasEval (evaluation k n x hx E) :=
    evaluation_hasEval_of_hasSubst k n x hx E hE
  have hsubst := evaluation_subst k n x hx E H hE hEeval
  have hformal := congrArg (evaluation k n x hx)
    (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket_recursion a)
  rw [map_add, map_mul, evaluation_X, evaluation_C] at hformal
  have hsource := evaluation_source_step k n i
  change evaluation k n x hx E = iterateInteger k n (i + 1) at hsource
  have htail : evaluation k n x hx (PowerSeries.subst E H) =
      evaluation k n (iterateInteger k n (i + 1))
        (iterateInteger_hasEval k n (i + 1)) H := by
    calc
      _ = evaluation k n (evaluation k n x hx E) hEeval H := hsubst
      _ = _ := DFunLike.congr_fun
        (evaluation_eq_of_point_eq k n
          (evaluation k n x hx E) (iterateInteger k n (i + 1))
          hEeval (iterateInteger_hasEval k n (i + 1)) hsource) H
  rw [htail] at hformal
  have hcoerce := congrArg
    (fun z : Valued.integer (NT0349CompletedActualGeneration.Level k n) => (z : Level k n)) hformal
  simpa [x, hx, H, E, map_add, map_mul, coefficientHom_C_base] using hcoerce

private theorem levelIterate_eq_piIterate (n m : ℕ) (x : Level k n) :
    NT0349CompletedActualGeneration.levelIterate k n m x =
      NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k)) m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (NT0349CompletedActualGeneration.levelIterate k n m x) ^ Nat.card k +
        NT0349CompletedActualGeneration.levelUniformizer k n *
          NT0349CompletedActualGeneration.levelIterate k n m x = _
      rw [ih]
      rfl

private theorem bracketValue_iterate_eq_finite (n m i : ℕ)
    (a : PowerSeries k)
    (htorsion : NT0349CompletedActualGeneration.levelIterate k n m
      (NT0349CompletedActualGeneration.levelIterate k n i
        (NT0349CompletedActualGeneration.root k n)) = 0) :
    ((evaluation k n (iterateInteger k n i) (iterateInteger_hasEval k n i)
        (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a) :
        Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (NT0349CompletedActualGeneration.coefficientHom k n)
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k))
        m a (NT0349CompletedActualGeneration.levelIterate k n i
          (NT0349CompletedActualGeneration.root k n)) := by
  induction m generalizing i a with
  | zero =>
      change NT0349CompletedActualGeneration.levelIterate k n i
        (NT0349CompletedActualGeneration.root k n) = 0 at htorsion
      have hxi : iterateInteger k n i = 0 := Subtype.ext htorsion
      rw [NT0349CompletedBracketAdjoin.bracket]
      simp only [Finset.range_zero, Finset.sum_empty]
      -- evaluation of a zero-constant formal bracket at the zero point
      have heval := DFunLike.congr_fun
        (evaluation_eq_of_point_eq k n (iterateInteger k n i) 0
          (iterateInteger_hasEval k n i) PowerSeries.HasEval.zero hxi)
        (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a)
      rw [heval]
      have h0 :
          evaluation k n 0 PowerSeries.HasEval.zero
            (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a) = 0 := by
        rw [evaluation, PowerSeries.coe_eval₂Hom]
        apply HasSum.unique
          (PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n)
            PowerSeries.HasEval.zero _)
        have hterm :
            (fun d : ℕ => coefficientHom k n
              (PowerSeries.coeff d
                (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a)) *
                (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ d) =
              (fun _ : ℕ => (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n))) := by
          funext d
          cases d with
          | zero => simp [LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket_constantCoeff,
                PowerSeries.coeff_zero_eq_constantCoeff_apply]
          | succ d => simp
        rw [hterm]
        exact hasSum_zero
      simp [h0]
  | succ m ih =>
      have hnext : NT0349CompletedActualGeneration.levelIterate k n m
          (NT0349CompletedActualGeneration.levelIterate k n (i + 1)
            (NT0349CompletedActualGeneration.root k n)) = 0 := by
        have ht := htorsion
        rw [levelIterate_eq_piIterate] at ht ⊢
        rw [levelIterate_eq_piIterate] at ht ⊢
        rw [← NT0349CompletedBracketAdjoin.piIterate_add_index] at ht ⊢
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
      rw [bracketValue_recursion, ih (i := i + 1)
        (a := LubinTate.EqualCharacteristic.equalCharacteristicPowerSeriesTail a) hnext,
        NT0349CompletedBracketAdjoin.bracket_succ_apply]
      simp only [LubinTate.EqualCharacteristic.equalCharacteristicPowerSeriesTail]
      rw [levelIterate_succ_point]
      rfl

theorem bracketValue_eq_finite (n : ℕ) (a : PowerSeries k) :
    ((bracketValue k n a : Valued.integer (NT0349CompletedActualGeneration.Level k n)) : Level k n) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (NT0349CompletedActualGeneration.coefficientHom k n)
        (algebraMap (Base k) (NT0349CompletedActualGeneration.Level k n) (NT0349CompletedActualGeneration.t k))
        (n + 1) a (NT0349CompletedActualGeneration.root k n) := by
  have h := bracketValue_iterate_eq_finite k n (n + 1) 0 a
    (by simpa [NT0349CompletedActualGeneration.levelIterate] using
      NT0349CompletedActualGeneration.root_torsion k n)
  simpa [bracketValue, iterateInteger, NT0349CompletedActualGeneration.levelIterate] using h

private theorem bracketValue_zero (n : ℕ) (a : PowerSeries k)
    (hx : NT0349CompletedActualGeneration.root k n = 0) :
    bracketValue k n a = 0 := by
  have hroot : rootInteger k n = 0 := Subtype.ext hx
  unfold bracketValue
  have hpoint :
      evaluation k n (rootInteger k n) (rootInteger_hasEval k n)
          (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a) =
        evaluation k n 0 PowerSeries.HasEval.zero
          (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a) := by
    have heq :
        evaluation k n (rootInteger k n) (rootInteger_hasEval k n) =
          evaluation k n 0 PowerSeries.HasEval.zero := by
      apply RingHom.ext
      intro f
      simp only [evaluation, PowerSeries.coe_eval₂Hom]
      exact congrArg (fun y => PowerSeries.eval₂ (coefficientHom k n) y f) hroot
    exact DFunLike.congr_fun heq _
  rw [hpoint]
  rw [evaluation, PowerSeries.coe_eval₂Hom]
  apply HasSum.unique
    (PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n)
      PowerSeries.HasEval.zero _)
  have hterm :
      (fun d : ℕ => coefficientHom k n
        (PowerSeries.coeff d
          (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket a)) *
        (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ d) =
      (fun _ : ℕ => (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n))) := by
    funext d
    cases d with
    | zero =>
        simp [LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket_constantCoeff,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ d => simp
  rw [hterm]
  exact hasSum_zero

noncomputable def thetaValue (u : (PowerSeries k)ˣ) (n : ℕ) :
    Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  evaluation k n (rootInteger k n) (rootInteger_hasEval k n)
    (LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeries u)

theorem thetaValue_hasSum (u : (PowerSeries k)ˣ) (n : ℕ) :
    HasSum (fun m : ℕ =>
      coefficientHom k n
        (PowerSeries.coeff m
          (LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeries u)) *
      rootInteger k n ^ m) (thetaValue k u n) := by
  rw [thetaValue, evaluation, PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (coefficientHom_continuous k n) (rootInteger_hasEval k n)
    (LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeries u)

private theorem bracketAtFrobeniusRoot_eq (u : (PowerSeries k)ˣ) (n : ℕ) :
    evaluation k n
      (integerFrobeniusLift k n u⁻¹ (rootInteger k n))
      (integerFrobeniusLift_hasEval k n u⁻¹ (rootInteger k n)
        (rootInteger_hasEval k n))
      (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket
        (u : PowerSeries k)) = rootInteger k n := by
  have hsemi := integerFrobeniusLift_evaluation k n u⁻¹
    (rootInteger k n) (rootInteger_hasEval k n)
    (LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket
      (u : PowerSeries k))
  rw [LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket_frobenius]
    at hsemi
  rw [← hsemi]
  apply Subtype.ext
  rw [integerFrobeniusLift_coe]
  change NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
    ((bracketValue k n (u : PowerSeries k) : Valued.integer (NT0349CompletedActualGeneration.Level k n)) :
      Level k n) = NT0349CompletedActualGeneration.root k n
  rw [bracketValue_eq_finite]
  have hcoeff (c : k) :
      NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
        (NT0349CompletedActualGeneration.coefficientHom k n c) =
      NT0349CompletedActualGeneration.coefficientHom k n c := by
    let f : (AlgebraicClosure k)⟦X⟧ :=
      PowerSeries.C (algebraMap k (AlgebraicClosure k) c)
    have h := integerFrobeniusLift_coefficientHom k n u⁻¹ f
    have hfixed : NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k f = f := by
      simpa only [f, PowerSeries.map_C] using
        (LubinTate.EqualCharacteristic.NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius_map_algebraMap
          (PowerSeries.C c : PowerSeries k))
    rw [hfixed] at h
    simpa only [coefficientHom_C_base k n c, integerFrobeniusLift_coe] using
      congrArg (fun z : Valued.integer (NT0349CompletedActualGeneration.Level k n) => (z : Level k n)) h
  have hiter (i : ℕ) (x : Level k n) :
      NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
        (NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
          (NT0349CompletedActualGeneration.levelUniformizer k n) i x) =
      NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
        (NT0349CompletedActualGeneration.levelUniformizer k n) i
        (NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹ x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [NT0349CompletedBracketAdjoin.piIterate, map_add, map_pow, map_mul, ih]
      have ht : NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
          (NT0349CompletedActualGeneration.levelUniformizer k n) =
          NT0349CompletedActualGeneration.levelUniformizer k n := by
        exact (NT0349CompletedActualGeneration.completedFrobeniusLift_base k n u⁻¹
          (NT0349CompletedActualGeneration.t k)).trans
          (by rw [NT0349CompletedActualGeneration.completedFrobenius_t]
              rfl)
      simpa only [NT0349CompletedActualGeneration.levelUniformizer] using
        congrArg (fun z : Level k n =>
          NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
              (NT0349CompletedActualGeneration.levelUniformizer k n) i
              (NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹ x) ^
            Nat.card k +
          z * NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
              (NT0349CompletedActualGeneration.levelUniformizer k n) i
              (NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹ x)) ht
  have hbracket (a : PowerSeries k) (x : Level k n) :
      NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
        (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
          (NT0349CompletedActualGeneration.coefficientHom k n)
          (NT0349CompletedActualGeneration.levelUniformizer k n)
          (n + 1) a x) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k)
        (NT0349CompletedActualGeneration.coefficientHom k n)
        (NT0349CompletedActualGeneration.levelUniformizer k n)
        (n + 1) a
        (NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹ x) := by
    simp only [NT0349CompletedBracketAdjoin.bracket, map_sum, map_mul, hcoeff, hiter]
  change NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
    (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
      (NT0349CompletedActualGeneration.coefficientHom k n)
      (NT0349CompletedActualGeneration.levelUniformizer k n)
      (n + 1) (u : PowerSeries k) (NT0349CompletedActualGeneration.root k n)) =
      NT0349CompletedActualGeneration.root k n
  rw [hbracket, NT0349CompletedActualGeneration.completedFrobeniusLift_root]
  change NT0349CompletedBracketAdjoin.bracket (Nat.card k)
    (NT0349CompletedActualGeneration.coefficientHom k n)
    (NT0349CompletedActualGeneration.levelUniformizer k n) (n + 1)
    (u : PowerSeries k)
    (NT0349CompletedBracketAdjoin.bracket (Nat.card k)
      (NT0349CompletedActualGeneration.coefficientHom k n)
      (NT0349CompletedActualGeneration.levelUniformizer k n) (n + 1)
      ((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
      (NT0349CompletedActualGeneration.root k n)) =
    NT0349CompletedActualGeneration.root k n
  simpa using (NT0349CompletedBracketAdjoin.bracket_unit_recover
    (NT0349CompletedActualGeneration.coefficientHom k n)
    (NT0349CompletedActualGeneration.levelUniformizer k n)
    n u⁻¹ (NT0349CompletedActualGeneration.root k n)
    (by simpa only [levelIterate_eq_piIterate] using
        NT0349CompletedActualGeneration.root_torsion k n))

theorem thetaValue_frobenius_fixed (u : (PowerSeries k)ˣ) (n : ℕ) :
    integerFrobeniusLift k n u⁻¹ (thetaValue k u n) =
      thetaValue k u n := by
  let x := rootInteger k n
  let hx := rootInteger_hasEval k n
  let y := integerFrobeniusLift k n u⁻¹ x
  let hy := integerFrobeniusLift_hasEval k n u⁻¹ x hx
  let H := LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket
    (u : PowerSeries k)
  let Θ := LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeries u
  have hsemi := integerFrobeniusLift_evaluation k n u⁻¹ x hx Θ
  have hformal :
      PowerSeries.map
        (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) Θ =
        PowerSeries.subst H Θ := by
    simpa only [H, Θ,
      LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeriesFrobenius]
      using
        (LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeriesFrobenius_eq_subst_directBracket
          u)
  have hH : PowerSeries.HasSubst H :=
    LubinTate.EqualCharacteristic.equalCharacteristicCompletedDirectBracket_hasSubst
      (u : PowerSeries k)
  have hHeval : PowerSeries.HasEval (evaluation k n y hy H) :=
    evaluation_hasEval_of_hasSubst k n y hy H hH
  have hsubst := evaluation_subst k n y hy H Θ hH hHeval
  have hpoint : evaluation k n y hy H = x := by
    simpa only [x, y, hy, H] using bracketAtFrobeniusRoot_eq k u n
  have heval :
      evaluation k n (evaluation k n y hy H) hHeval Θ =
      evaluation k n x hx Θ :=
    DFunLike.congr_fun
      (evaluation_eq_of_point_eq k n
        (evaluation k n y hy H) x hHeval hx hpoint) Θ
  change integerFrobeniusLift k n u⁻¹ (evaluation k n x hx Θ) =
    evaluation k n x hx Θ
  calc
    _ = evaluation k n y hy
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) Θ) := hsemi
    _ = evaluation k n y hy (PowerSeries.subst H Θ) := by rw [hformal]
    _ = evaluation k n (evaluation k n y hy H) hHeval Θ := hsubst
    _ = evaluation k n x hx Θ := heval

theorem thetaValue_field_frobenius_fixed (u : (PowerSeries k)ˣ) (n : ℕ) :
    NT0349CompletedActualGeneration.completedFrobeniusLift k n u⁻¹
        (thetaValue k u n : Level k n) =
      (thetaValue k u n : Level k n) := by
  exact congrArg (fun z : Valued.integer (NT0349CompletedActualGeneration.Level k n) => (z : Level k n))
    (thetaValue_frobenius_fixed k u n)

end
end NT0349CompletedAnalytic

/- Continued port of DirectThetaIteration.lean (Apache 2.0; Naganori Yamaguchi). -/
namespace LubinTate.EqualCharacteristic
open scoped PowerSeries

variable {k : Type*} [Field k] [Finite k]

noncomputable def nt0349ThetaTwist (u : k⟦X⟧ˣ) :
    ℕ → ((AlgebraicClosure k)⟦X⟧)⟦X⟧
  | 0 => equalCharacteristicDirectThetaSeries u
  | i + 1 => PowerSeries.map
      (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
      (nt0349ThetaTwist u i)

theorem nt0349ThetaTwist_constantCoeff (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.constantCoeff (nt0349ThetaTwist u i) = 0 := by
  induction i with
  | zero => exact equalCharacteristicDirectThetaSeries_constantCoeff u
  | succ i ih =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at ih ⊢
      simp only [nt0349ThetaTwist, PowerSeries.coeff_map, ih, map_zero]

theorem nt0349ThetaTwist_hasSubst (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.HasSubst (nt0349ThetaTwist u i) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (nt0349ThetaTwist_constantCoeff u i)

set_option maxHeartbeats 2000000 in
theorem nt0349ThetaTwist_intertwines (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (nt0349ThetaTwist u (i + 1)) =
      PowerSeries.subst (nt0349ThetaTwist u i)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  induction i with
  | zero =>
      simpa [nt0349ThetaTwist, equalCharacteristicDirectThetaSeriesFrobenius]
        using equalCharacteristicDirectThetaSeries_intertwines u
  | succ i ih =>
      have h := congrArg
        (PowerSeries.map (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)) ih
      change
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (nt0349ThetaTwist u (i + 1))).map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) =
        (PowerSeries.subst (nt0349ThetaTwist u i)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u))).map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k) at h
      rw [PowerSeries.map_subst
          (equalCharacteristicCompletedLubinTateSeries_hasSubst
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)),
        PowerSeries.map_subst (nt0349ThetaTwist_hasSubst u i)] at h
      have hs : PowerSeries.map
          (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
          equalCharacteristicCompletedLubinTateSeries (k := k) PowerSeries.X := by
        simp [equalCharacteristicCompletedLubinTateSeries]
      have ht : PowerSeries.map
          (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u)) =
          equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u) := by
        simp [equalCharacteristicCompletedLubinTateSeries,
          equalCharacteristicDirectCompletedTargetUniformizer_frobenius]
      change
        PowerSeries.subst
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
            (equalCharacteristicCompletedLubinTateSeries (k := k)
              (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)))
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
            (nt0349ThetaTwist u (i + 1))) =
        PowerSeries.subst
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
            (nt0349ThetaTwist u i))
          (PowerSeries.map
            (NT0349CompletedCoefficientFrobenius.powerSeriesFrobenius k)
            (equalCharacteristicCompletedLubinTateSeries (k := k)
              (equalCharacteristicDirectCompletedTargetUniformizer u))) at h
      rw [hs, ht] at h
      simpa only [nt0349ThetaTwist] using h

end LubinTate.EqualCharacteristic

namespace NT0349CompletedAnalytic
open scoped PowerSeries
variable (k : Type*) [Field k] [Finite k]

noncomputable def targetUniformizerInteger (u : (PowerSeries k)ˣ) (n : ℕ) :
    Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  coefficientHom k n
    (LubinTate.EqualCharacteristic.equalCharacteristicDirectCompletedTargetUniformizer u)

noncomputable def twistAtIterate (u : (PowerSeries k)ˣ) (n i : ℕ) :
    Valued.integer (NT0349CompletedActualGeneration.Level k n) :=
  evaluation k n (iterateInteger k n i) (iterateInteger_hasEval k n i)
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)

private theorem twistAtIterate_hasEval (u : (PowerSeries k)ˣ) (n i : ℕ) :
    PowerSeries.HasEval (twistAtIterate k u n i) := by
  exact evaluation_hasEval_of_hasSubst k n
    (iterateInteger k n i) (iterateInteger_hasEval k n i)
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist_hasSubst u i)

theorem twistAtIterate_zero (u : (PowerSeries k)ˣ) (n : ℕ) :
    twistAtIterate k u n 0 = thetaValue k u n := by
  rfl

theorem twistAtIterate_succ (u : (PowerSeries k)ˣ) (n i : ℕ) :
    twistAtIterate k u n (i + 1) =
      twistAtIterate k u n i ^ Nat.card k +
        targetUniformizerInteger k u n * twistAtIterate k u n i := by
  let x := iterateInteger k n i
  let hx := iterateInteger_hasEval k n i
  let source := LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries
    (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let target := LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries
    (k := k)
    (LubinTate.EqualCharacteristic.equalCharacteristicDirectCompletedTargetUniformizer u)
  let twist := LubinTate.EqualCharacteristic.nt0349ThetaTwist u i
  let nextTwist := LubinTate.EqualCharacteristic.nt0349ThetaTwist u (i + 1)
  have hsourceEval : PowerSeries.HasEval (evaluation k n x hx source) :=
    evaluation_hasEval_of_hasSubst k n x hx source
      (LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries_hasSubst _)
  have htwistEval : PowerSeries.HasEval (evaluation k n x hx twist) :=
    evaluation_hasEval_of_hasSubst k n x hx twist
      (LubinTate.EqualCharacteristic.nt0349ThetaTwist_hasSubst u i)
  have hleft := evaluation_subst k n x hx source nextTwist
    (LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries_hasSubst _)
    hsourceEval
  have hright := evaluation_subst k n x hx twist target
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist_hasSubst u i)
    htwistEval
  have hformal := congrArg (evaluation k n x hx)
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist_intertwines u i)
  have hevaluated :
      evaluation k n (evaluation k n x hx source) hsourceEval nextTwist =
        evaluation k n (evaluation k n x hx twist) htwistEval target := by
    calc
      _ = evaluation k n x hx (PowerSeries.subst source nextTwist) := hleft.symm
      _ = evaluation k n x hx (PowerSeries.subst twist target) := by
        simpa only [source, nextTwist, twist, target] using hformal
      _ = _ := hright
  have hstep := evaluation_source_step k n i
  have hevalstep :
      evaluation k n x hx source = iterateInteger k n (i + 1) := hstep
  have hevalstep' : PowerSeries.HasEval (iterateInteger k n (i + 1)) :=
    iterateInteger_hasEval k n (i + 1)
  have hfun := evaluation_eq_of_point_eq k n
    (evaluation k n x hx source) (iterateInteger k n (i + 1))
    hsourceEval hevalstep' hevalstep
  have hevaluated' :
      evaluation k n (iterateInteger k n (i + 1)) hevalstep' nextTwist =
        evaluation k n (evaluation k n x hx twist) htwistEval target :=
    (DFunLike.congr_fun hfun nextTwist).symm.trans hevaluated
  simpa only [twistAtIterate, targetUniformizerInteger, target, twist, nextTwist,
    LubinTate.EqualCharacteristic.equalCharacteristicCompletedLubinTateSeries,
    map_add, map_pow, map_mul, evaluation_X, evaluation_C] using hevaluated'

theorem iterateInteger_level_torsion (n : ℕ) :
    iterateInteger k n (n + 1) = 0 := by
  apply Subtype.ext
  change NT0349CompletedActualGeneration.levelIterate k n (n + 1)
      (NT0349CompletedActualGeneration.root k n) = 0
  exact NT0349CompletedActualGeneration.root_torsion k n

theorem twistAtIterate_final_zero (u : (PowerSeries k)ˣ) (n : ℕ) :
    twistAtIterate k u n (n + 1) = 0 := by
  have hx : iterateInteger k n (n + 1) = 0 :=
    iterateInteger_level_torsion k n
  have hzeroEval :
      evaluation k n (iterateInteger k n (n + 1))
        (iterateInteger_hasEval k n (n + 1)) =
      evaluation k n (0 : Valued.integer
        (NT0349CompletedActualGeneration.Level k n))
        (by simpa using
          (PowerSeries.HasEval.zero :
            PowerSeries.HasEval
              (0 : Valued.integer
                (NT0349CompletedActualGeneration.Level k n)))) :=
    evaluation_eq_of_point_eq k n _ _ _ _ hx
  have hvalue := DFunLike.congr_fun hzeroEval
    (LubinTate.EqualCharacteristic.nt0349ThetaTwist u (n + 1))
  rw [twistAtIterate, hvalue]
  have hzero : PowerSeries.HasEval (0 : Valued.integer
      (NT0349CompletedActualGeneration.Level k n)) := PowerSeries.HasEval.zero
  have hsum : HasSum (fun m : ℕ =>
      coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u (n + 1))) *
        (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ m)
      (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) := by
    have hterms : (fun m : ℕ =>
        coefficientHom k n (PowerSeries.coeff m
          (LubinTate.EqualCharacteristic.nt0349ThetaTwist u (n + 1))) *
          (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ m) =
        fun _ ↦ 0 := by
      funext m
      cases m with
      | zero =>
          simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            LubinTate.EqualCharacteristic.nt0349ThetaTwist_constantCoeff]
      | succ m => simp
    rw [hterms]
    exact hasSum_zero
  have hun := hsum.unique (PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n)
    hzero (LubinTate.EqualCharacteristic.nt0349ThetaTwist u (n + 1)))
  rw [evaluation, PowerSeries.coe_eval₂Hom]
  exact hun.symm


/-! ## Norm preservation and primitivity of the theta value (2026-10-21 leaf)

The generic nonarchimedean inverse-function estimate is ported from the
recovered reference
`LubinTate/EqualCharacteristic/CompletedLevel/ThetaLocalInverse.lean`
(`integralPowerSeriesEvaluation_norm_sub` with its helpers).  The application
is ported from `DirectThetaAtCompletedLevel.lean`
(`equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_norm` and
`equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_not_torsion_pred`):
the twisted theta iterate has the same norm as the source iterate, hence is
nonzero at level `n`. -/

end NT0349CompletedAnalytic

namespace NT0349UltrametricAux

open scoped NormedField NNReal

variable {ι E : Type*}

private theorem norm_finset_sum_le_of_norm_le
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {f : ι → E} (t : Finset ι) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ t, ‖f i‖ ≤ C) :
    ‖∑ i ∈ t, f i‖ ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hC
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ t, f i)).trans
        (max_le (hf a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- A convergent series in an ultrametric group has norm bounded by any
common bound for all its terms. -/
theorem norm_le_of_hasSum_of_norm_le
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {f : ι → E} {s : E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) (hs : HasSum f s) :
    ‖s‖ ≤ C := by
  classical
  have hpartial : ∀ t : Finset ι, ‖∑ i ∈ t, f i‖ ≤ C := by
    intro t
    exact norm_finset_sum_le_of_norm_le t hC (fun i _ ↦ hf i)
  have hsClosed : s ∈ Metric.closedBall (0 : E) C :=
    Metric.isClosed_closedBall.mem_of_tendsto hs
      (Filter.Eventually.of_forall fun t ↦ by
        simpa [Metric.mem_closedBall] using hpartial t)
  simpa [Metric.mem_closedBall] using hsClosed

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

/-- The two-variable geometric factor in `x^n-y^n` is bounded by the
larger of `‖x‖` and `‖y‖` on the open unit ball, once `n ≥ 2`. -/
private theorem norm_geomSum₂_le_max
    (x y : L) (n : ℕ) (hn : 2 ≤ n)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤
      max ‖x‖ ‖y‖ := by
  let r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  apply norm_finset_sum_le_of_norm_le (Finset.range n) hr0
  intro i hiMem
  have hi : i < n := Finset.mem_range.mp hiMem
  have hxi : ‖x‖ ^ i ≤ r ^ i :=
      pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) _
  have hyi : ‖y‖ ^ (n - 1 - i) ≤ r ^ (n - 1 - i) :=
      pow_le_pow_left₀ (norm_nonneg y) (le_max_right _ _) _
  rw [norm_mul, norm_pow, norm_pow]
  calc
    ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) ≤ r ^ i * r ^ (n - 1 - i) :=
      mul_le_mul hxi hyi (pow_nonneg (norm_nonneg y) _) (pow_nonneg hr0 _)
    _ = r ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    _ = r ^ (n - 2) * r := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    _ ≤ 1 * r :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) hr0
    _ = r := one_mul r

/-- Higher power differences contract strictly relative to `x-y` on the
open unit ball. -/
private theorem norm_pow_sub_pow_le_max_mul_norm_sub
    (x y : L) (n : ℕ) (hn : 2 ≤ n)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x ^ n - y ^ n‖ ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by
  rw [← (Commute.all x y).mul_geom_sum₂ n, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_geomSum₂_le_max x y n hn hx hy) (norm_nonneg (x - y))

/-- Nonarchimedean inverse-function estimate for an integral power series,
field-level form.  Ported from the recovered reference
(`integralPowerSeriesEvaluation_norm_sub` in
`CompletedLevel/ThetaLocalInverse.lean`). -/
theorem integralPowerSeriesEvaluation_norm_sub
    (c : ℕ → L) (hc : ∀ m, ‖c m‖ ≤ 1) (hc₁ : ‖c 1‖ = 1)
    (x y fx fy : L)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hfx : HasSum (fun m : ℕ ↦ c m * x ^ m) fx)
    (hfy : HasSum (fun m : ℕ ↦ c m * y ^ m) fy) :
    ‖fx - fy‖ = ‖x - y‖ := by
  by_cases hxy : x = y
  · subst y
    have hvalue : fx = fy := hfx.unique hfy
    subst fy
    simp
  let term : ℕ → L :=
    fun m ↦ c m * x ^ m - c m * y ^ m
  let linear : L := c 1 * (x - y)
  let remainder : L := (fx - fy) - linear
  let r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  have hdiff : HasSum term (fx - fy) := by
    simpa only [term] using hfx.sub hfy
  have hprefix : ∑ i ∈ Finset.range 2, term i = linear := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [term, linear]
    ring
  have htail : HasSum (fun m : ℕ ↦ term (m + 2)) remainder := by
    have h := (hasSum_nat_add_iff' (f := term) 2).2 hdiff
    rwa [hprefix] at h
  have htermBound : ∀ m : ℕ,
      ‖term (m + 2)‖ ≤ r * ‖x - y‖ := by
    intro m
    change ‖c (m + 2) * x ^ (m + 2) -
      c (m + 2) * y ^ (m + 2)‖ ≤ r * ‖x - y‖
    rw [← mul_sub, norm_mul]
    calc
      ‖c (m + 2)‖ * ‖x ^ (m + 2) - y ^ (m + 2)‖ ≤
          1 * (r * ‖x - y‖) :=
        mul_le_mul (hc _) (by
          simpa only [r] using
            norm_pow_sub_pow_le_max_mul_norm_sub x y (m + 2) (by omega) hx hy)
          (norm_nonneg _) zero_le_one
      _ = r * ‖x - y‖ := one_mul _
  have hremainder_le : ‖remainder‖ ≤ r * ‖x - y‖ :=
    norm_le_of_hasSum_of_norm_le
      (mul_nonneg hr0 (norm_nonneg (x - y))) htermBound htail
  have hsubpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hremainder_lt : ‖remainder‖ < ‖x - y‖ :=
    hremainder_le.trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr1 hsubpos)
  have hlinear : ‖linear‖ = ‖x - y‖ := by
    change ‖c 1 * (x - y)‖ = ‖x - y‖
    rw [norm_mul, hc₁, one_mul]
  have hdecomp : fx - fy = linear + remainder := by
    simp [remainder]
  rw [hdecomp]
  calc
    ‖linear + remainder‖ = max ‖linear‖ ‖remainder‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (hlinear.trans_ne hremainder_lt.ne')
    _ = ‖x - y‖ := by
      rw [hlinear, max_eq_left hremainder_lt.le]

end NT0349UltrametricAux

namespace NT0349CompletedAnalytic

open scoped PowerSeries

variable (k : Type*) [Field k] [Finite k]

/-- The first coefficient of every Frobenius twist of the direct theta
series is a power-series unit. -/
theorem twist_coeff_one_isUnit (u : (PowerSeries k)ˣ) (i : ℕ) :
    IsUnit (PowerSeries.coeff 1
      (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) := by
  induction i with
  | zero =>
      rw [LubinTate.EqualCharacteristic.nt0349ThetaTwist,
        LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaSeries,
        LubinTate.EqualCharacteristic.equalCharacteristicQAdditiveSeries_coeff_one,
        LubinTate.EqualCharacteristic.equalCharacteristicDirectThetaCoefficient_zero]
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      apply isUnit_iff_ne_zero.mpr
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact LubinTate.EqualCharacteristic.equalCharacteristicSemilinearUnit_constantCoeff_ne_zero
        _ _
  | succ i ih =>
      rw [LubinTate.EqualCharacteristic.nt0349ThetaTwist,
        PowerSeries.coeff_map]
      exact IsUnit.map _ ih

set_option maxHeartbeats 4000000 in
/-- The `i`-th Frobenius-twisted theta evaluation at the `i`-th source
iterate preserves the norm.  Ported from the recovered reference
(`equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_norm`). -/
theorem twistAtIterate_norm (u : (PowerSeries k)ˣ) (n i : ℕ) :
    ‖(twistAtIterate k u n i : NT0349CompletedActualGeneration.Level k n)‖ =
      ‖(iterateInteger k n i : NT0349CompletedActualGeneration.Level k n)‖ := by
  have hcb : ∀ m : ℕ, ‖(coefficientHom k n
      (PowerSeries.coeff m (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
        NT0349CompletedActualGeneration.Level k n)‖ ≤ 1 := by
    intro m
    change spectralNorm (NT0349CompletedActualGeneration.Base k)
      (NT0349CompletedActualGeneration.Level k n)
      (algebraMap (NT0349CompletedActualGeneration.Base k)
        (NT0349CompletedActualGeneration.Level k n)
        ((powerSeriesToBaseInteger k
          (PowerSeries.coeff m
            (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i))) :
          NT0349CompletedActualGeneration.Base k)) ≤ 1
    rw [spectralNorm_extends, Valued.toNormedField.norm_le_one_iff]
    exact (powerSeriesToBaseInteger k _).property
  have hc1 : ‖(coefficientHom k n
      (PowerSeries.coeff 1 (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
        NT0349CompletedActualGeneration.Level k n)‖ = 1 := by
    have h1 : IsUnit (coefficientHom k n (PowerSeries.coeff 1
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i))) :=
      IsUnit.map _ (twist_coeff_one_isUnit k u i)
    obtain ⟨U, hU⟩ := h1
    rw [show ((coefficientHom k n (PowerSeries.coeff 1
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i))) :
          NT0349CompletedActualGeneration.Level k n) =
        ((U : Valued.integer (NT0349CompletedActualGeneration.Level k n)) :
          NT0349CompletedActualGeneration.Level k n) from by rw [hU]]
    exact Valued.integer.norm_coe_unit U
  -- integer-level HasSum for the twisted evaluation at the source iterate
  have hfxI : HasSum (fun m : ℕ ↦
      coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) *
        (iterateInteger k n i) ^ m)
      (twistAtIterate k u n i) := by
    have hgen := PowerSeries.hasSum_eval₂ (coefficientHom_continuous k n)
      (iterateInteger_hasEval k n i)
      (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)
    rw [twistAtIterate, evaluation, PowerSeries.coe_eval₂Hom]
    exact hgen
  -- transport to the field
  have hfxL : HasSum (fun m : ℕ ↦
      (coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
          NT0349CompletedActualGeneration.Level k n) *
        ((iterateInteger k n i : NT0349CompletedActualGeneration.Level k n)) ^ m)
      ((twistAtIterate k u n i : NT0349CompletedActualGeneration.Level k n)) := by
    have h := hfxI.map
      ((Valued.integer (NT0349CompletedActualGeneration.Level k n)).toAddSubgroup.subtype)
      (by
        show Continuous fun x :
            Valued.integer (NT0349CompletedActualGeneration.Level k n) =>
              (x : NT0349CompletedActualGeneration.Level k n)
        exact continuous_subtype_val)
    apply h.congr_fun
    intro m
    show (coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
          NT0349CompletedActualGeneration.Level k n) *
        ((iterateInteger k n i : NT0349CompletedActualGeneration.Level k n)) ^ m =
      ((coefficientHom k n (PowerSeries.coeff m
          (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) *
        (iterateInteger k n i) ^ m : Valued.integer
          (NT0349CompletedActualGeneration.Level k n)) :
        NT0349CompletedActualGeneration.Level k n)
    rw [Subring.coe_mul, Subring.coe_pow]
  -- integer-level HasSum for the zero evaluation point
  have hfyI : HasSum (fun m : ℕ ↦
      coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) *
        (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ m)
      0 := by
    have hterms : (fun m : ℕ ↦
        coefficientHom k n (PowerSeries.coeff m
          (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) *
          (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ m) =
        fun _ ↦ 0 := by
      funext m
      cases m with
      | zero =>
          simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            LubinTate.EqualCharacteristic.nt0349ThetaTwist_constantCoeff]
      | succ m => simp
    rw [hterms]
    exact hasSum_zero
  have hfyL : HasSum (fun m : ℕ ↦
      (coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
          NT0349CompletedActualGeneration.Level k n) *
        ((0 : NT0349CompletedActualGeneration.Level k n)) ^ m)
      (0 : NT0349CompletedActualGeneration.Level k n) := by
    have h := hfyI.map
      ((Valued.integer (NT0349CompletedActualGeneration.Level k n)).toAddSubgroup.subtype)
      (by
        show Continuous fun x :
            Valued.integer (NT0349CompletedActualGeneration.Level k n) =>
              (x : NT0349CompletedActualGeneration.Level k n)
        exact continuous_subtype_val)
    apply h.congr_fun
    intro m
    show (coefficientHom k n (PowerSeries.coeff m
        (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
          NT0349CompletedActualGeneration.Level k n) *
        ((0 : NT0349CompletedActualGeneration.Level k n)) ^ m =
      ((coefficientHom k n (PowerSeries.coeff m
          (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) *
        (0 : Valued.integer (NT0349CompletedActualGeneration.Level k n)) ^ m :
          Valued.integer (NT0349CompletedActualGeneration.Level k n)) :
        NT0349CompletedActualGeneration.Level k n)
    rw [Subring.coe_mul, Subring.coe_pow]
    simp
  have hfin := NT0349UltrametricAux.integralPowerSeriesEvaluation_norm_sub
    (fun m : ℕ => (coefficientHom k n
      (PowerSeries.coeff m (LubinTate.EqualCharacteristic.nt0349ThetaTwist u i)) :
        NT0349CompletedActualGeneration.Level k n))
    hcb hc1
    ((iterateInteger k n i : NT0349CompletedActualGeneration.Level k n))
    (0 : NT0349CompletedActualGeneration.Level k n)
    ((twistAtIterate k u n i : NT0349CompletedActualGeneration.Level k n))
    0
    (iterate_norm_lt_one k n i) (by simp) hfxL hfyL
  simpa only [sub_zero] using hfin

/-- The twisted theta iterate does not vanish at the previous level:
`thetaValue` is not target-torsion at level `n`.  Ported from the recovered
reference
(`equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_not_torsion_pred`). -/
theorem twistAtIterate_pred_ne_zero (u : (PowerSeries k)ˣ) (n : ℕ) :
    twistAtIterate k u n n ≠ 0 := by
  intro hzero
  have hnorm := twistAtIterate_norm k u n n
  rw [hzero] at hnorm
  simp only [ZeroMemClass.coe_zero, norm_zero] at hnorm
  have hsrc : iterateInteger k n n ≠ 0 := by
    intro hz
    exact NT0349CompletedActualGeneration.root_not_torsion_pred k n
      (congrArg Subtype.val hz)
  exact hsrc (norm_eq_zero.mp hnorm.symm)

/-- Primitivity package: the theta value is target-torsion at level `n + 1`
but not at level `n`. -/
theorem thetaValue_primitive_target_torsion (u : (PowerSeries k)ˣ) (n : ℕ) :
    twistAtIterate k u n (n + 1) = 0 ∧ twistAtIterate k u n n ≠ 0 :=
  ⟨twistAtIterate_final_zero k u n, twistAtIterate_pred_ne_zero k u n⟩

end NT0349CompletedAnalytic

#print axioms NT0349CompletedAnalytic.twistAtIterate_norm
#print axioms NT0349CompletedAnalytic.twistAtIterate_pred_ne_zero
#print axioms NT0349CompletedAnalytic.thetaValue_primitive_target_torsion

/-! ## 2026-10-21 (pm): model-side port — Frobenius fixed field of the
completed base, and the changed Lubin–Tate primitive polynomial. -/

namespace NT0349ModelSide

open scoped LaurentSeries PowerSeries

variable (k : Type*) [Field k] [Finite k]

/-- Elements of the algebraic closure fixed by the `q`-power map are exactly
the embedded finite-field coefficients. -/
theorem pow_card_fixed_mem_range (x : AlgebraicClosure k)
    (hx : x ^ Nat.card k = x) :
    x ∈ (algebraMap k (AlgebraicClosure k)).range := by
  letI : Fintype k := Fintype.ofFinite k
  have hxint : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hroot : Polynomial.aeval x
      (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) = 0 := by
    have he : Polynomial.aeval x
        (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) =
        x ^ Nat.card k - x := by
      simp
    rw [he, sub_eq_zero]
    exact hx
  have hdiv : minpoly k x ∣ (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) :=
    minpoly.dvd k x hroot
  have hsplit : ((Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).map
      (algebraMap k k)).Splits := by
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.isSplittingField_sub k k).splits
  have hmonic : (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).Monic := by
    exact Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]
      exact WithBot.one_lt_coe.mpr (Finite.one_lt_card : 1 < Nat.card k))
  have hpolyne : ((Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).map
      (algebraMap k k)) ≠ 0 :=
    (hmonic.map _).ne_zero
  have hminsplit : ((minpoly k x).map (algebraMap k k)).Splits :=
    hsplit.of_dvd hpolyne (Polynomial.map_dvd _ hdiv)
  exact hxint.mem_range_algebraMap_of_minpoly_splits hminsplit

/-- The fixed field of coefficientwise Frobenius on the completed
unramified Laurent base is exactly the embedded `k((X))`. -/
theorem completedFrobenius_fixed_iff (x : NT0349CompletedActualGeneration.Base k) :
    NT0349CompletedLaurentFrobenius.frobenius k x = x ↔
      x ∈ (NT0349CompletedLaurentFrobenius.baseMap k).range := by
  constructor
  · intro hx
    have hcoeff : ∀ m : ℤ,
        x.coeff m ∈ (algebraMap k (AlgebraicClosure k)).range := by
      intro m
      apply pow_card_fixed_mem_range k
      have h : (NT0349CompletedLaurentFrobenius.frobenius k x).coeff m =
          x.coeff m :=
        congrFun (congrArg HahnSeries.coeff hx) m
      rw [NT0349CompletedLaurentFrobenius.frobenius_coeff] at h
      exact h
    have hsupp : BddBelow (Function.support (fun m => Classical.choose (hcoeff m))) := by
      refine ⟨x.order, ?_⟩
      intro m hm
      rw [Function.mem_support] at hm
      have hc : x.coeff m ≠ 0 := by
        intro hz
        apply hm
        apply (algebraMap k (AlgebraicClosure k)).injective
        rw [map_zero]
        exact (Classical.choose_spec (hcoeff m)).trans hz
      exact le_of_not_gt (fun hlt => hc (HahnSeries.coeff_eq_zero_of_lt_order hlt))
    refine ⟨HahnSeries.ofSuppBddBelow (fun m => Classical.choose (hcoeff m)) hsupp, ?_⟩
    apply HahnSeries.ext
    funext m
    change (HahnSeries.map (HahnSeries.ofSuppBddBelow
        (fun m => Classical.choose (hcoeff m)) hsupp)
      (algebraMap k (AlgebraicClosure k))).coeff m = x.coeff m
    rw [HahnSeries.map_coeff, HahnSeries.coeff_ofSuppBddBelow]
    exact Classical.choose_spec (hcoeff m)
  · rintro ⟨y, rfl⟩
    exact NT0349CompletedLaurentFrobenius.frobenius_baseMap k y

end NT0349ModelSide

namespace NT0349ModelSide

section ChangedPoly

variable {F : Type*} [Field F]

/-- The Lubin–Tate polynomial iterate over a coefficient power-series ring. -/
private def cpIterate (q : ℕ) (t : F⟦X⟧) : ℕ → Polynomial (F⟦X⟧)
  | 0 => Polynomial.X
  | n + 1 => (cpIterate q t n) ^ q + Polynomial.C t * cpIterate q t n

/-- The primitive level polynomial over the power-series ring. -/
private def cpPrim (q : ℕ) (t : F⟦X⟧) (n : ℕ) : Polynomial (F⟦X⟧) :=
  (cpIterate q t n) ^ (q - 1) + Polynomial.C t

private theorem cpIterate_monic_natDegree (q : ℕ) (hq : 1 < q) (t : F⟦X⟧) (n : ℕ) :
    (cpIterate q t n).Monic ∧ (cpIterate q t n).natDegree = q ^ n := by
  induction n with
  | zero => simp [cpIterate]
  | succ n ih =>
      obtain ⟨hmonic, hdegree⟩ := ih
      let P := cpIterate q t n
      have hpos : 0 < P.natDegree := by
        rw [hdegree]
        exact pow_pos (by omega) _
      have hlt : (Polynomial.C t * P).natDegree < (P ^ q).natDegree := by
        rw [Polynomial.natDegree_pow, hdegree]
        have hle : (Polynomial.C t * P).natDegree ≤ P.natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        rw [hdegree] at hle
        exact lt_of_le_of_lt hle (by
          nlinarith [pow_pos (by omega : 0 < q) n])
      have hdeg : (P ^ q).natDegree = q ^ (n + 1) := by
        rw [Polynomial.natDegree_pow, hdegree, pow_succ]
        exact Nat.mul_comm _ _
      have hmonicpow : (P ^ q).Monic := hmonic.pow _
      have hmonic' : ((P ^ q) + Polynomial.C t * P).Monic :=
        hmonicpow.add_of_left (Polynomial.degree_lt_degree hlt)
      constructor
      · simpa [cpIterate, P] using hmonic'
      · show ((P ^ q) + Polynomial.C t * P).natDegree = _
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg]

private theorem cpPrim_monic_natDegree (q : ℕ) (hq : 1 < q) (t : F⟦X⟧) (n : ℕ) :
    (cpPrim q t n).Monic ∧ (cpPrim q t n).natDegree = (q - 1) * q ^ n := by
  obtain ⟨hP, hd⟩ := cpIterate_monic_natDegree q hq t n
  let P := cpIterate q t n
  have hpow : (P ^ (q - 1)).Monic := hP.pow _
  have hpos : 0 < (q - 1) * q ^ n :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq) (pow_pos (by omega) _)
  have hdegpow : (P ^ (q - 1)).natDegree = (q - 1) * q ^ n := by
    rw [Polynomial.natDegree_pow, hd]
  have hlt : (Polynomial.C t).natDegree < (P ^ (q - 1)).natDegree := by
    rw [Polynomial.natDegree_C, hdegpow]
    exact hpos
  have hmonic : (P ^ (q - 1) + Polynomial.C t).Monic :=
    hpow.add_of_left (Polynomial.degree_lt_degree hlt)
  constructor
  · simpa [cpPrim, P] using hmonic
  · change (P ^ (q - 1) + Polynomial.C t).natDegree = _
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdegpow]

/-- The iterate reduces to the pure power modulo `X` when the parameter is
divisible by `X`. -/
private theorem cpIterate_modX (q : ℕ) (t : F⟦X⟧) (ht : PowerSeries.X ∣ t) (n : ℕ) :
    (cpIterate q t n).map (PowerSeries.constantCoeff (R := F)) =
      Polynomial.X ^ q ^ n := by
  have ht0 : PowerSeries.constantCoeff (R := F) t = 0 := by
    obtain ⟨c, hc⟩ := ht
    rw [hc, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  induction n with
  | zero => simp [cpIterate]
  | succ n ih =>
      simp only [cpIterate, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_C]
      rw [ih, ht0, Polynomial.C_0, zero_mul, add_zero, ← pow_mul, pow_succ,
        Nat.mul_comm]

/-- The primitive polynomial reduces to `X^d` modulo `X`. -/
private theorem cpPrim_modX (q : ℕ) (t : F⟦X⟧) (ht : PowerSeries.X ∣ t) (n : ℕ) :
    (cpPrim q t n).map (PowerSeries.constantCoeff (R := F)) =
      Polynomial.X ^ ((q - 1) * q ^ n) := by
  have ht0 : PowerSeries.constantCoeff (R := F) t = 0 := by
    obtain ⟨c, hc⟩ := ht
    rw [hc, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  simp only [cpPrim, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [cpIterate_modX q t ht n, ht0, Polynomial.C_0, add_zero, ← pow_mul,
    Nat.mul_comm (q ^ n) (q - 1)]

/-- The constant coefficient of the primitive polynomial is the parameter. -/
private theorem cpPrim_coeff_zero (q : ℕ) (hq : 1 < q) (t : F⟦X⟧) (n : ℕ) :
    (cpPrim q t n).coeff 0 = t := by
  have hzero : ∀ m : ℕ, (cpIterate q t m).eval 0 = 0 := by
    intro m
    induction m with
    | zero => simp [cpIterate]
    | succ m ih =>
        simp only [cpIterate, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C]
        rw [ih, mul_zero, add_zero]
        exact zero_pow (by omega)
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [cpPrim, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    hzero n]
  rw [zero_pow (Nat.sub_pos_of_lt hq).ne', zero_add]

/-- The iterate maps across a coefficient change of rings. -/
private theorem cpIterate_map (q : ℕ) (t : F⟦X⟧) {E : Type*} [Field E]
    (φ : F⟦X⟧ →+* E) (n : ℕ) :
    (cpIterate q t n).map φ =
      NT0349CompletedBracketAdjoin.piPolynomialIterate q (φ t) n := by
  induction n with
  | zero => simp [cpIterate, NT0349CompletedBracketAdjoin.piPolynomialIterate]
  | succ n ih =>
      simp only [cpIterate, NT0349CompletedBracketAdjoin.piPolynomialIterate,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C]
      rw [ih]

/-- The primitive polynomial maps across a coefficient change of rings. -/
private theorem cpPrim_map (q : ℕ) (t : F⟦X⟧) {E : Type*} [Field E]
    (φ : F⟦X⟧ →+* E) (n : ℕ) :
    (cpPrim q t n).map φ =
      NT0349CompletedBracketAdjoin.primitivePolynomial q (φ t) n := by
  simp only [cpPrim, NT0349CompletedBracketAdjoin.primitivePolynomial,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [cpIterate_map]

/-- The iterate maps across a coefficient ring homomorphism of power-series
rings. -/
private theorem cpIterate_map_ring {F : Type*} [Field F] (q : ℕ) (t : F⟦X⟧)
    {F' : Type*} [Field F'] (g : F →+* F') (n : ℕ) :
    (cpIterate q t n).map (PowerSeries.map g) =
      cpIterate q (PowerSeries.map g t) n := by
  induction n with
  | zero => simp [cpIterate]
  | succ m ih =>
      simp only [cpIterate, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_C]
      rw [ih]

/-- The primitive polynomial maps across a coefficient ring homomorphism of
power-series rings. -/
private theorem cpPrim_map_ring {F : Type*} [Field F] (q : ℕ) (t : F⟦X⟧)
    {F' : Type*} [Field F'] (g : F →+* F') (n : ℕ) :
    (cpPrim q t n).map (PowerSeries.map g) =
      cpPrim q (PowerSeries.map g t) n := by
  simp only [cpPrim, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [cpIterate_map_ring]

/-- An element of a field that is torsion at level `n+1` but not at level
`n` is a root of the primitive level polynomial. -/
theorem primitivePolynomial_isRoot_of_torsion {E : Type*} [Field E]
    (q : ℕ) (hq : 1 < q) (t : E) (n : ℕ) (x : E)
    (h1 : NT0349CompletedBracketAdjoin.piIterate q t (n + 1) x = 0)
    (h0 : NT0349CompletedBracketAdjoin.piIterate q t n x ≠ 0) :
    ((NT0349CompletedBracketAdjoin.primitivePolynomial q t n)).IsRoot x := by
  have hq1 : 1 ≤ q := hq.le
  have hfact : NT0349CompletedBracketAdjoin.piIterate q t (n + 1) x =
      NT0349CompletedBracketAdjoin.piIterate q t n x *
        ((NT0349CompletedBracketAdjoin.piIterate q t n x) ^ (q - 1) + t) := by
    have key : ∀ y : E, y ^ q = y * y ^ (q - 1) := by
      intro y
      conv_lhs => rw [show q = (q - 1) + 1 from (Nat.sub_add_cancel hq1).symm]
      rw [pow_succ', mul_comm]
    change (NT0349CompletedBracketAdjoin.piIterate q t n x) ^ q +
        t * NT0349CompletedBracketAdjoin.piIterate q t n x = _
    rw [key]
    ring
  rw [hfact] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h h0
  · rw [Polynomial.IsRoot,
      NT0349CompletedBracketAdjoin.eval_primitivePolynomial]
    exact h

end ChangedPoly

end NT0349ModelSide

namespace NT0349ModelSide

section ChangedLaurent

variable (k : Type*) [Field k] [Finite k]

private theorem one_lt_card : 1 < Nat.card k := Finite.one_lt_card

/-- The changed integral primitive polynomial with parameter `u·X`. -/
private def changedIntegralPrim (u : k⟦X⟧ˣ) (n : ℕ) : Polynomial (k⟦X⟧) :=
  cpPrim (Nat.card k) ((u : k⟦X⟧) * PowerSeries.X) n

private theorem changedIntegralPrim_monic (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).Monic :=
  (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).1

private theorem changedIntegralPrim_natDegree (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).natDegree = (Nat.card k - 1) * Nat.card k ^ n :=
  (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).2

private theorem changedIntegralPrim_modX (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).map (PowerSeries.constantCoeff (R := k)) =
      Polynomial.X ^ ((Nat.card k - 1) * Nat.card k ^ n) :=
  cpPrim_modX (Nat.card k) _ (Dvd.intro (u : k⟦X⟧) (mul_comm _ _)) n

private theorem changedIntegralPrim_coeff_zero (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).coeff 0 = (u : k⟦X⟧) * PowerSeries.X :=
  cpPrim_coeff_zero (Nat.card k) (one_lt_card k) _ n

private theorem u_mul_X_notMem_span_X_sq (u : k⟦X⟧ˣ) :
    (u : k⟦X⟧) * PowerSeries.X ∉
      (Ideal.span ({PowerSeries.X} : Set (k⟦X⟧))) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨a, ha⟩
  have hc : (u : k⟦X⟧) = PowerSeries.X * a := by
    apply mul_right_cancel₀ (PowerSeries.X_ne_zero (R := k))
    calc (u : k⟦X⟧) * PowerSeries.X = PowerSeries.X ^ 2 * a := ha
      _ = (PowerSeries.X * a) * PowerSeries.X := by ring
  have hu : IsUnit (PowerSeries.constantCoeff (u : k⟦X⟧)) :=
    PowerSeries.isUnit_constantCoeff _ (Units.isUnit u)
  rw [hc, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hu
  exact (not_isUnit_zero) hu

private theorem changedIntegralPrim_isEisensteinAt (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).IsEisensteinAt
      (Ideal.span ({PowerSeries.X} : Set (k⟦X⟧))) := by
  let Q := changedIntegralPrim k u n
  let d := (Nat.card k - 1) * Nat.card k ^ n
  have hm : Q.Monic := changedIntegralPrim_monic k u n
  refine hm.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff ((changedIntegralPrim k u n).coeff i) =
          (Polynomial.X ^ d : Polynomial k).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg (fun p : Polynomial k => p.coeff i)
          (changedIntegralPrim_modX k u n)
    have hid : i < d := by
      simpa [Q, d, changedIntegralPrim_natDegree k u n] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [changedIntegralPrim_coeff_zero]
    exact u_mul_X_notMem_span_X_sq k u

private theorem changedIntegralPrim_irreducible (u : k⟦X⟧ˣ) (n : ℕ) :
    Irreducible (changedIntegralPrim k u n) := by
  apply (changedIntegralPrim_isEisensteinAt k u n).irreducible
    PowerSeries.span_X_isPrime
  · exact (changedIntegralPrim_monic k u n).isPrimitive
  · rw [changedIntegralPrim_natDegree]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_card k))
      (pow_pos Nat.card_pos _)

/-- The changed primitive polynomial over the Laurent field `k((X))`. -/
noncomputable def changedLaurentPrim (u : k⟦X⟧ˣ) (n : ℕ) : Polynomial (k⸨X⸩) :=
  (changedIntegralPrim k u n).map (algebraMap k⟦X⟧ k⸨X⸩)

/-- The changed Laurent uniformizer `uX` in `k((X))`. -/
noncomputable def changedLaurentUniformizer (u : k⟦X⟧ˣ) : k⸨X⸩ :=
  algebraMap k⟦X⟧ k⸨X⸩ ((u : k⟦X⟧) * PowerSeries.X)

theorem changedLaurentPrim_monic (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedLaurentPrim k u n).Monic :=
  (changedIntegralPrim_monic k u n).map _

theorem changedLaurentPrim_natDegree (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedLaurentPrim k u n).natDegree = (Nat.card k - 1) * Nat.card k ^ n := by
  rw [changedLaurentPrim,
    (changedIntegralPrim_monic k u n).natDegree_map,
    changedIntegralPrim_natDegree]

theorem changedLaurentPrim_irreducible (u : k⟦X⟧ˣ) (n : ℕ) :
    Irreducible (changedLaurentPrim k u n) :=
  ((changedIntegralPrim_monic k u n).irreducible_iff_irreducible_map_fraction_map).mp
    (changedIntegralPrim_irreducible k u n)

theorem changedLaurentPrim_coeff_zero (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedLaurentPrim k u n).coeff 0 = changedLaurentUniformizer k u := by
  rw [changedLaurentPrim, changedLaurentUniformizer, Polynomial.coeff_map,
    changedIntegralPrim_coeff_zero]

/-- The changed Laurent polynomial is the field-level primitive polynomial
with parameter `uX`. -/
theorem changedLaurentPrim_eq_primitivePolynomial (u : k⟦X⟧ˣ) (n : ℕ) :
    changedLaurentPrim k u n =
      NT0349CompletedBracketAdjoin.primitivePolynomial (Nat.card k)
        (changedLaurentUniformizer k u) n :=
  cpPrim_map (Nat.card k) _ (algebraMap k⟦X⟧ k⸨X⸩) n

end ChangedLaurent

end NT0349ModelSide

namespace NT0349ModelSide

section LevelSide

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The canonical `k((X))`-algebra structure on the completed base. -/
noncomputable instance laurentBaseAlgebra : Algebra k⸨X⸩ (Base k) :=
  NT0349CompletedLaurentFrobenius.baseAlgebra k

/-- The canonical `k((X))`-algebra structure on the completed level field. -/
noncomputable instance laurentLevelAlgebra (n : ℕ) : Algebra k⸨X⸩ (Level k n) :=
  finiteLaurentLevelAlgebra k n

/-- A power series embedded into Laurent series has zero coefficients in
negative degree. -/
private theorem ofPowerSeries_coeff_neg {A : Type*} [Field A] (g : A⟦X⟧) (m : ℤ)
    (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ A g).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_range
  rintro ⟨a, ha⟩
  have h1 : (0 : ℤ) ≤ m := ha ▸ Int.natCast_nonneg a
  exact absurd h1 (not_le_of_gt hm)

/-- The coefficient embedding commutes with the power-series-to-Laurent
inclusion. -/
private theorem baseMap_ofPowerSeries (f : k⟦X⟧) :
    NT0349CompletedLaurentFrobenius.baseMap k (algebraMap k⟦X⟧ k⸨X⸩ f) =
      algebraMap (AlgebraicClosure k)⟦X⟧ (Base k)
        (PowerSeries.map (algebraMap k (AlgebraicClosure k)) f) := by
  apply HahnSeries.ext
  funext m
  change (HahnSeries.map ((algebraMap k⟦X⟧ k⸨X⸩) f)
      (algebraMap k (AlgebraicClosure k))).coeff m =
    ((algebraMap (AlgebraicClosure k)⟦X⟧ (Base k))
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) f)).coeff m
  rw [HahnSeries.map_coeff, LaurentSeries.coe_algebraMap,
    LaurentSeries.coe_algebraMap]
  by_cases hm : 0 ≤ m
  · rw [Int.eq_natAbs_of_nonneg hm, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  · push_neg at hm
    rw [ofPowerSeries_coeff_neg f m hm, ofPowerSeries_coeff_neg _ m hm, map_zero]

/-- The analytic target uniformizer equals the `k((X))`-algebra image of the
changed Laurent uniformizer in the completed level. -/
private theorem targetUniformizerInteger_coe_eq_algebraMap (u : k⟦X⟧ˣ) (n : ℕ) :
    ((NT0349CompletedAnalytic.targetUniformizerInteger k u n :
        Valued.integer (Level k n)) : Level k n) =
      algebraMap k⸨X⸩ (Level k n) (changedLaurentUniformizer k u) := by
  have hcomp : algebraMap k⸨X⸩ (Level k n) =
      (algebraMap (Base k) (Level k n)).comp
        (NT0349CompletedLaurentFrobenius.baseMap k) := rfl
  rw [changedLaurentUniformizer, hcomp, RingHom.comp_apply,
    baseMap_ofPowerSeries]
  show ((NT0349CompletedAnalytic.coefficientHom k n
      (LubinTate.EqualCharacteristic.equalCharacteristicDirectCompletedTargetUniformizer u) :
      Valued.integer (Level k n)) : Level k n) = _
  show (algebraMap (Base k) (Level k n))
      ((LubinTate.EqualCharacteristic.equalCharacteristicDirectCompletedTargetUniformizer u :
        (AlgebraicClosure k)⟦X⟧) : Base k) = _
  rw [LubinTate.EqualCharacteristic.equalCharacteristicDirectCompletedTargetUniformizer]
  simp only [map_mul, PowerSeries.map_X, LaurentSeries.coe_algebraMap]

/-- The `i`-th twisted theta iterate, viewed in the completed level, is the
algebraic Lubin–Tate iterate of the theta value at the changed
uniformizer. -/
private theorem piIterate_eq_twistAtIterate_coe (u : k⟦X⟧ˣ) (n i : ℕ) :
    NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
        (algebraMap k⸨X⸩ (Level k n) (changedLaurentUniformizer k u)) i
        ((NT0349CompletedAnalytic.thetaValue k u n : Valued.integer (Level k n)) : Level k n) =
      ((NT0349CompletedAnalytic.twistAtIterate k u n i :
        Valued.integer (Level k n)) : Level k n) := by
  induction i with
  | zero =>
      show ((NT0349CompletedAnalytic.thetaValue k u n : Valued.integer (Level k n)) : Level k n) = _
      rw [NT0349CompletedAnalytic.twistAtIterate_zero]
  | succ i ih =>
      show NT0349CompletedBracketAdjoin.piIterate (Nat.card k) _ i _ ^ Nat.card k +
          algebraMap k⸨X⸩ (Level k n) (changedLaurentUniformizer k u) *
            NT0349CompletedBracketAdjoin.piIterate (Nat.card k) _ i _ = _
      rw [ih]
      have h := congrArg (fun z : Valued.integer (Level k n) => (z : Level k n))
        (NT0349CompletedAnalytic.twistAtIterate_succ k u n i)
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow] at h
      rw [h, targetUniformizerInteger_coe_eq_algebraMap]

/-- The primitive polynomial over a field base-changes along a field
embedding, compatibly with the parameter. -/
private theorem piPolynomialIterate_map_field (q : ℕ) {E E' : Type*} [Field E]
    [Field E'] (t : E) (φ : E →+* E') (n : ℕ) :
    (NT0349CompletedBracketAdjoin.piPolynomialIterate q t n).map φ =
      NT0349CompletedBracketAdjoin.piPolynomialIterate q (φ t) n := by
  induction n with
  | zero => simp [NT0349CompletedBracketAdjoin.piPolynomialIterate]
  | succ m ih =>
      unfold NT0349CompletedBracketAdjoin.piPolynomialIterate
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C]
      rw [ih]

/-- The primitive polynomial over a field base-changes along a field
embedding, compatibly with the parameter. -/
private theorem primitivePolynomial_map_field (q : ℕ) {E E' : Type*} [Field E]
    [Field E'] (t : E) (φ : E →+* E') (n : ℕ) :
    (NT0349CompletedBracketAdjoin.primitivePolynomial q t n).map φ =
      NT0349CompletedBracketAdjoin.primitivePolynomial q (φ t) n := by
  unfold NT0349CompletedBracketAdjoin.primitivePolynomial
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]
  rw [piPolynomialIterate_map_field]

/-- The theta value is a root of the mapped changed primitive polynomial:
`thetaValue` is primitive `uX`-torsion in the completed level. -/
theorem thetaValue_isRoot_changedLaurentPrim (u : k⟦X⟧ˣ) (n : ℕ) :
    ((changedLaurentPrim k u n).map
        (algebraMap k⸨X⸩ (Level k n))).IsRoot
      ((NT0349CompletedAnalytic.thetaValue k u n : Valued.integer (Level k n)) : Level k n) := by
  rw [changedLaurentPrim_eq_primitivePolynomial, primitivePolynomial_map_field]
  apply primitivePolynomial_isRoot_of_torsion (Nat.card k) (one_lt_card k)
  · rw [piIterate_eq_twistAtIterate_coe,
      NT0349CompletedAnalytic.twistAtIterate_final_zero]
    rfl
  · rw [piIterate_eq_twistAtIterate_coe]
    intro hzero
    exact NT0349CompletedAnalytic.twistAtIterate_pred_ne_zero k u n
      (Subtype.ext hzero)

/-- The minimal polynomial of the theta value over the Laurent base is the
changed primitive polynomial. -/
theorem thetaValue_minpoly_laurent (u : k⟦X⟧ˣ) (n : ℕ) :
    minpoly k⸨X⸩
        ((NT0349CompletedAnalytic.thetaValue k u n : Valued.integer (Level k n)) : Level k n) =
      changedLaurentPrim k u n := by
  have hroot : Polynomial.aeval
      ((NT0349CompletedAnalytic.thetaValue k u n : Valued.integer (Level k n)) : Level k n)
      (changedLaurentPrim k u n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact thetaValue_isRoot_changedLaurentPrim k u n
  have hmin := minpoly.eq_of_irreducible
    (changedLaurentPrim_irreducible k u n) hroot
  rw [(changedLaurentPrim_monic k u n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The completed level's standard uniformizer, viewed through the
`k((X))`-algebra structure, is the Laurent image of `X`. -/
private theorem levelUniformizer_eq_algebraMap (n : ℕ) :
    levelUniformizer k n =
      algebraMap k⸨X⸩ (Level k n)
        (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧)) := by
  have hcomp : algebraMap k⸨X⸩ (Level k n) =
      (algebraMap (Base k) (Level k n)).comp
        (NT0349CompletedLaurentFrobenius.baseMap k) := rfl
  rw [hcomp, RingHom.comp_apply, baseMap_ofPowerSeries, PowerSeries.map_X]
  show algebraMap (Base k) (Level k n) (HahnSeries.single 1 (1 : AlgebraicClosure k)) = _
  rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]

/-- The algebraic Lubin–Tate iterate at the level uniformizer agrees with
the chain's `levelIterate`. -/
private theorem piIterate_eq_levelIterate (n i : ℕ) (x : Level k n) :
    NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
        (levelUniformizer k n) i x =
      levelIterate k n i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
      show (NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
          (levelUniformizer k n) i x) ^ Nat.card k +
        levelUniformizer k n * _ = _
      rw [ih]
      rfl

/-- The chosen root is a root of the standard (`u = 1`) changed primitive
polynomial mapped to the completed level. -/
theorem root_isRoot_changedLaurentPrim_one (n : ℕ) :
    ((changedLaurentPrim k 1 n).map
        (algebraMap k⸨X⸩ (Level k n))).IsRoot (root k n) := by
  have hparam : changedLaurentUniformizer k 1 =
      algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧) := by
    rw [changedLaurentUniformizer, Units.val_one, one_mul]
  rw [changedLaurentPrim_eq_primitivePolynomial, primitivePolynomial_map_field,
    hparam, ← levelUniformizer_eq_algebraMap]
  apply primitivePolynomial_isRoot_of_torsion (Nat.card k) (one_lt_card k)
  · rw [piIterate_eq_levelIterate]
    exact root_torsion k n
  · rw [piIterate_eq_levelIterate]
    exact root_not_torsion_pred k n

/-- The minimal polynomial of the chosen root over the Laurent base is the
standard primitive polynomial. -/
theorem root_minpoly_laurent (n : ℕ) :
    minpoly k⸨X⸩ (root k n) = changedLaurentPrim k 1 n := by
  have hroot : Polynomial.aeval (root k n) (changedLaurentPrim k 1 n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact root_isRoot_changedLaurentPrim_one k n
  have hmin := minpoly.eq_of_irreducible
    (changedLaurentPrim_irreducible k 1 n) hroot
  rw [(changedLaurentPrim_monic k 1 n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

end LevelSide

end NT0349ModelSide

namespace NT0349ModelSide

section CompletedBase

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The primitive level polynomial with parameter a unit multiple of `X` is
Eisenstein at `X`, over any coefficient field. -/
private theorem cpPrim_isEisensteinAt_unit_mul_X {F : Type*} [Field F]
    (q : ℕ) (hq : 1 < q) (u : F⟦X⟧ˣ) (n : ℕ) :
    (cpPrim q ((u : F⟦X⟧) * PowerSeries.X) n).IsEisensteinAt
      (Ideal.span ({PowerSeries.X} : Set (F⟦X⟧))) := by
  let Q := cpPrim q ((u : F⟦X⟧) * PowerSeries.X) n
  let d := (q - 1) * q ^ n
  have hm : Q.Monic := (cpPrim_monic_natDegree q hq _ n).1
  refine hm.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff ((cpPrim q ((u : F⟦X⟧) * PowerSeries.X) n).coeff i) =
          (Polynomial.X ^ d : Polynomial F).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg (fun p : Polynomial F => p.coeff i)
          (cpPrim_modX q _ (Dvd.intro (u : F⟦X⟧) (mul_comm _ _)) n)
    have hid : i < d := by
      simpa [Q, d, (cpPrim_monic_natDegree q hq _ n).2] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [cpPrim_coeff_zero q hq]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    have hc : (u : F⟦X⟧) = PowerSeries.X * a := by
      apply mul_right_cancel₀ (PowerSeries.X_ne_zero (R := F))
      calc (u : F⟦X⟧) * PowerSeries.X = PowerSeries.X ^ 2 * a := ha
        _ = (PowerSeries.X * a) * PowerSeries.X := by ring
    have hu : IsUnit (PowerSeries.constantCoeff (u : F⟦X⟧)) :=
      PowerSeries.isUnit_constantCoeff _ (Units.isUnit u)
    rw [hc, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hu
    exact not_isUnit_zero hu

/-- The mapped unit power series over the algebraic-closure coefficients. -/
private noncomputable def mappedUnit (u : k⟦X⟧ˣ) : (AlgebraicClosure k)⟦X⟧ˣ :=
  Units.map (PowerSeries.map (algebraMap k (AlgebraicClosure k))).toMonoidHom u

private theorem mappedUnit_coe (u : k⟦X⟧ˣ) :
    ((mappedUnit k u : (AlgebraicClosure k)⟦X⟧ˣ) : (AlgebraicClosure k)⟦X⟧) =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) := by
  simp [mappedUnit]

/-- The changed primitive polynomial over the completed unramified base. -/
private noncomputable def changedCompletedPrim (u : k⟦X⟧ˣ) (n : ℕ) :
    Polynomial (Base k) :=
  (cpPrim (Nat.card k) ((mappedUnit k u : (AlgebraicClosure k)⟦X⟧) *
    PowerSeries.X) n).map (algebraMap (AlgebraicClosure k)⟦X⟧ (Base k))

private theorem changedCompletedPrim_monic (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedCompletedPrim k u n).Monic :=
  (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).1.map _

private theorem changedCompletedPrim_natDegree (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedCompletedPrim k u n).natDegree = (Nat.card k - 1) * Nat.card k ^ n := by
  rw [changedCompletedPrim,
    (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).1.natDegree_map,
    (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).2]

private theorem changedCompletedPrim_irreducible (u : k⟦X⟧ˣ) (n : ℕ) :
    Irreducible (changedCompletedPrim k u n) := by
  have hirr : Irreducible (cpPrim (Nat.card k)
      ((mappedUnit k u : (AlgebraicClosure k)⟦X⟧) * PowerSeries.X) n) := by
    apply (cpPrim_isEisensteinAt_unit_mul_X (Nat.card k) (one_lt_card k) _ n
      |>.irreducible PowerSeries.span_X_isPrime)
    · exact (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).1.isPrimitive
    · rw [(cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).2]
      exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_card k))
        (pow_pos Nat.card_pos _)
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    (cpPrim_monic_natDegree (Nat.card k) (one_lt_card k) _ n).1).mp hirr

/-- The scalar tower on the completed level, via the chain's algebra. -/
private theorem laurentLevelAlgebraMap_eq (n : ℕ) :
    (algebraMap k⸨X⸩ (Level k n)) =
      (algebraMap (Base k) (Level k n)).comp
        (NT0349CompletedLaurentFrobenius.baseMap k) := rfl

/-- The changed Laurent polynomial base-changed to the completed base equals
the changed completed polynomial. -/
private theorem changedLaurentPrim_map_baseMap (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedLaurentPrim k u n).map
        (NT0349CompletedLaurentFrobenius.baseMap k) =
      changedCompletedPrim k u n := by
  have hcomp : (NT0349CompletedLaurentFrobenius.baseMap k).comp
        (algebraMap k⟦X⟧ k⸨X⸩) =
      (algebraMap (AlgebraicClosure k)⟦X⟧ (Base k)).comp
        (PowerSeries.map (algebraMap k (AlgebraicClosure k))) :=
    RingHom.ext (baseMap_ofPowerSeries k)
  rw [changedLaurentPrim, changedIntegralPrim, changedCompletedPrim,
    Polynomial.map_map, hcomp, ← Polynomial.map_map, cpPrim_map_ring,
    map_mul, PowerSeries.map_X, mappedUnit_coe]

/-- The theta value is a root of the changed completed primitive polynomial
mapped to the level field. -/
theorem thetaValue_isRoot_changedCompletedPrim (u : k⟦X⟧ˣ) (n : ℕ) :
    ((changedCompletedPrim k u n).map
        (algebraMap (Base k) (Level k n))).IsRoot
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) := by
  rw [← changedLaurentPrim_map_baseMap, Polynomial.map_map]
  rw [show (algebraMap (Base k) (Level k n)).comp
        (NT0349CompletedLaurentFrobenius.baseMap k) =
      algebraMap k⸨X⸩ (Level k n) from (laurentLevelAlgebraMap_eq k n).symm]
  exact thetaValue_isRoot_changedLaurentPrim k u n

/-- The minimal polynomial of the theta value over the completed base is the
changed completed primitive polynomial. -/
theorem thetaValue_minpoly_completedBase (u : k⟦X⟧ˣ) (n : ℕ) :
    minpoly (Base k)
        ((NT0349CompletedAnalytic.thetaValue k u n :
          Valued.integer (Level k n)) : Level k n) =
      changedCompletedPrim k u n := by
  have hroot : Polynomial.aeval
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n)
      (changedCompletedPrim k u n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact thetaValue_isRoot_changedCompletedPrim k u n
  have hmin := minpoly.eq_of_irreducible
    (changedCompletedPrim_irreducible k u n) hroot
  rw [(changedCompletedPrim_monic k u n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

end CompletedBase

end NT0349ModelSide

namespace NT0349ModelSide

section FixedField

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The theta value is integral over the completed unramified base. -/
private theorem thetaValue_isIntegral_completedBase (u : k⟦X⟧ˣ) (n : ℕ) :
    IsIntegral (Base k)
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) :=
  ⟨changedCompletedPrim k u n, changedCompletedPrim_monic k u n, by
    rw [← Polynomial.eval_map]
    exact thetaValue_isRoot_changedCompletedPrim k u n⟩

/-- The theta value generates the completed level over the completed
unramified base: the changed primitive polynomial has the full degree
`(q-1)q^n`. -/
theorem thetaValue_adjoin_completedBase_eq_top (u : k⟦X⟧ˣ) (n : ℕ) :
    IntermediateField.adjoin (Base k)
      ({((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n)} : Set (Level k n)) = ⊤ := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq (Base k)
    ((NT0349CompletedAnalytic.thetaValue k u n :
      Valued.integer (Level k n)) : Level k n)).2
  rw [thetaValue_minpoly_completedBase, changedCompletedPrim_natDegree,
    (rootPowerBasis k n).finrank, ← PowerBasis.natDegree_minpoly,
    rootPowerBasis_gen, root_minpoly,
    (primitivePolynomial_monic_natDegree k n).2]

/-- The completed power basis of the theta value. -/
noncomputable def thetaValueCompletedPowerBasis (u : k⟦X⟧ˣ) (n : ℕ) :
    PowerBasis (Base k) (Level k n) := by
  apply PowerBasis.ofAdjoinEqTop
    (thetaValue_isIntegral_completedBase k u n)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (thetaValue_isIntegral_completedBase k u n).isAlgebraic,
    thetaValue_adjoin_completedBase_eq_top k u n,
    IntermediateField.top_toSubalgebra]

@[simp] theorem thetaValueCompletedPowerBasis_gen (u : k⟦X⟧ˣ) (n : ℕ) :
    (thetaValueCompletedPowerBasis k u n).gen =
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) :=
  PowerBasis.ofAdjoinEqTop_gen _ _

/-- A lift-fixed element of the completed level lies in the Laurent field
generated by the theta value.  Ported from the recovered reference
`CompletedFrobeniusFixedFieldCoefficientDescent.lean`. -/
theorem completedFrobeniusLift_fixed_mem_adjoin_thetaValue (u : k⟦X⟧ˣ) (n : ℕ)
    (x : Level k n) (hx : completedFrobeniusLift k n u⁻¹ x = x) :
    x ∈ IntermediateField.adjoin k⸨X⸩
      ({((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n)} : Set (Level k n)) := by
  let pb : PowerBasis (Base k) (Level k n) := thetaValueCompletedPowerBasis k u n
  let S : IntermediateField k⸨X⸩ (Level k n) :=
    IntermediateField.adjoin k⸨X⸩
      ({((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n)} : Set (Level k n))
  have hdeltaCoeff (c : Base k) :
      completedFrobeniusLift k n u⁻¹ (algebraMap (Base k) (Level k n) c) =
        algebraMap (Base k) (Level k n) (completedFrobenius k c) :=
    completedFrobeniusLift_base k n u⁻¹ c
  have hdeltaY : completedFrobeniusLift k n u⁻¹
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) =
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) :=
    NT0349CompletedAnalytic.thetaValue_field_frobenius_fixed k u n
  have hdeltaBasis (i : Fin pb.dim) :
      completedFrobeniusLift k n u⁻¹ (pb.basis i) = pb.basis i := by
    rw [pb.coe_basis, map_pow, show pb.gen = _ from
      thetaValueCompletedPowerBasis_gen k u n, hdeltaY]
  have hsemisum :
      (∑ i : Fin pb.dim, completedFrobenius k (pb.basis.repr x i) •
          pb.basis i) = x := by
    calc
      (∑ i : Fin pb.dim, completedFrobenius k (pb.basis.repr x i) •
          pb.basis i) =
          completedFrobeniusLift k n u⁻¹
            (∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          hdeltaCoeff, hdeltaBasis]
      _ = completedFrobeniusLift k n u⁻¹ x := by rw [pb.basis.sum_repr]
      _ = x := hx
  have hcoeff (i : Fin pb.dim) :
      completedFrobenius k (pb.basis.repr x i) = pb.basis.repr x i := by
    have hrepr := congrArg pb.basis.repr hsemisum
    have hi := congrArg (fun c ↦ c i) hrepr
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single', mul_one] at hi
    rw [Finsupp.coe_finset_sum, Finset.sum_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Finsupp.single_eq_same] using hi
    · intro j hj hji
      exact Finsupp.single_eq_of_ne hji.symm
    · simp
  change x ∈ S
  rw [← pb.basis.sum_repr x]
  apply S.sum_mem
  intro i hi
  rw [pb.coe_basis, Algebra.smul_def]
  apply S.mul_mem
  · rcases (completedFrobenius_fixed_iff k (pb.basis.repr x i)).1 (hcoeff i) with
      ⟨c, hc⟩
    change algebraMap (Base k) (Level k n) (pb.basis.repr x i) ∈ S
    rw [← hc]
    rw [show algebraMap (Base k) (Level k n)
        (NT0349CompletedLaurentFrobenius.baseMap k c) =
        algebraMap k⸨X⸩ (Level k n) c from by
      rw [laurentLevelAlgebraMap_eq]
      rfl]
    exact S.algebraMap_mem c
  · have hgen : pb.gen ∈ S := by
      rw [show pb.gen = _ from thetaValueCompletedPowerBasis_gen k u n]
      exact IntermediateField.mem_adjoin_simple_self k⸨X⸩ _
    simpa using S.pow_mem hgen i.val

/-- The Frobenius fixed field equals the Laurent field generated by the
theta value.  Ported from the recovered reference
`CompletedFrobeniusFixedFieldGeneration.lean`. -/
theorem completedFrobeniusFixedField_eq_adjoin_thetaValue (u : k⟦X⟧ˣ) (n : ℕ) :
    completedFrobeniusFixedField k n u⁻¹ =
      IntermediateField.adjoin k⸨X⸩
        ({((NT0349CompletedAnalytic.thetaValue k u n :
          Valued.integer (Level k n)) : Level k n)} : Set (Level k n)) := by
  apply le_antisymm
  · intro x hx
    apply completedFrobeniusLift_fixed_mem_adjoin_thetaValue k u n x
    change x ∈ IntermediateField.fixedField
      (completedFrobeniusSubgroup k n u⁻¹) at hx
    exact (IntermediateField.mem_fixedField_iff
      (H := completedFrobeniusSubgroup k n u⁻¹) x).1 hx
      (completedFrobeniusAlgEquiv k n u⁻¹)
      (Subgroup.mem_zpowers _)
  · exact adjoin_le_completedFrobeniusFixedField k n u⁻¹ _
      (NT0349CompletedAnalytic.thetaValue_field_frobenius_fixed k u n)

/-- The theta value is integral over the Laurent base. -/
private theorem thetaValue_isIntegral_laurent (u : k⟦X⟧ˣ) (n : ℕ) :
    IsIntegral k⸨X⸩
      ((NT0349CompletedAnalytic.thetaValue k u n :
        Valued.integer (Level k n)) : Level k n) :=
  ⟨changedLaurentPrim k u n, changedLaurentPrim_monic k u n, by
    rw [← Polynomial.eval_map]
    exact thetaValue_isRoot_changedLaurentPrim k u n⟩

/-- The Frobenius fixed field has degree `(q-1)q^n` over the Laurent
base. -/
theorem completedFrobeniusFixedField_finrank (u : k⟦X⟧ˣ) (n : ℕ) :
    Module.finrank k⸨X⸩ (completedFrobeniusFixedField k n u⁻¹) =
      (Nat.card k - 1) * Nat.card k ^ n := by
  let E := IntermediateField.adjoin k⸨X⸩
    ({((NT0349CompletedAnalytic.thetaValue k u n :
      Valued.integer (Level k n)) : Level k n)} : Set (Level k n))
  have hfield : completedFrobeniusFixedField k n u⁻¹ = E :=
    completedFrobeniusFixedField_eq_adjoin_thetaValue k u n
  calc
    Module.finrank k⸨X⸩ (completedFrobeniusFixedField k n u⁻¹) =
        Module.finrank k⸨X⸩ E :=
      (IntermediateField.equivOfEq hfield).toLinearEquiv.finrank_eq
    _ = (Nat.card k - 1) * Nat.card k ^ n := by
      dsimp only [E]
      rw [IntermediateField.adjoin.finrank (thetaValue_isIntegral_laurent k u n),
        thetaValue_minpoly_laurent, changedLaurentPrim_natDegree]

end FixedField

end NT0349ModelSide

namespace NT0349ModelSide

section NormComputation

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The chosen root is integral over the Laurent base. -/
theorem root_isIntegral_laurent (n : ℕ) :
    IsIntegral k⸨X⸩ (root k n) :=
  ⟨changedLaurentPrim k 1 n, changedLaurentPrim_monic k 1 n, by
    rw [← Polynomial.eval_map]
    exact root_isRoot_changedLaurentPrim_one k n⟩

open NT0349CompletedActualGeneration

/-- The negative generator of a simple finite extension has norm equal to
the constant coefficient of its monic minimal polynomial.  (Copied from
`NT0349RamifiedPortNormGenerator.lean`, itself adapted from the recovered
reference `FiniteLevel/NormUniformity.lean`.) -/
theorem norm_neg_adjoin_generator
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (α : Ω) (hα : IsIntegral K α) :
    let E := IntermediateField.adjoin K {α}
    Algebra.norm K
      (-(IntermediateField.AdjoinSimple.gen K α : E)) =
      (minpoly K α).coeff 0 := by
  let E := IntermediateField.adjoin K {α}
  let pb := IntermediateField.adjoin.powerBasis hα
  have hgen : (IntermediateField.AdjoinSimple.gen K α : E) = pb.gen := by
    apply Subtype.ext
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hmin : minpoly K pb.gen = minpoly K α := by
    simpa [E, pb, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen]
  have hdim : Module.finrank K E = pb.dim :=
    pb.finrank
  rw [show -(IntermediateField.AdjoinSimple.gen K α : E) = -pb.gen by rw [hgen],
    show (-pb.gen : E) = algebraMap K E (-1) * pb.gen by simp,
    map_mul, Algebra.norm_algebraMap,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hdim, hmin]
  calc
    (-1 : K) ^ pb.dim * ((-1 : K) ^ pb.dim * (minpoly K α).coeff 0) =
        ((-1 : K) ^ 2) ^ pb.dim * (minpoly K α).coeff 0 := by
      rw [← mul_assoc, ← pow_add, show pb.dim + pb.dim = 2 * pb.dim by omega,
        pow_mul]
    _ = (minpoly K α).coeff 0 := by simp

/-- The theta value as an element of the completed level field. -/
private noncomputable def thetaL (u : k⟦X⟧ˣ) (n : ℕ) : Level k n :=
  ((NT0349CompletedAnalytic.thetaValue k u n :
    Valued.integer (Level k n)) : Level k n)

private theorem thetaL_def (u : k⟦X⟧ˣ) (n : ℕ) :
    thetaL k u n = ((NT0349CompletedAnalytic.thetaValue k u n :
      Valued.integer (Level k n)) : Level k n) := rfl

/-- The theta value is nonzero: it is not torsion at the previous
level. -/
private theorem thetaL_ne_zero (u : k⟦X⟧ˣ) (n : ℕ) : thetaL k u n ≠ 0 := by
  intro h0
  have hpi : ∀ m : ℕ, NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
      (algebraMap k⸨X⸩ (Level k n) (changedLaurentUniformizer k u)) m
      (0 : Level k n) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        show (NT0349CompletedBracketAdjoin.piIterate (Nat.card k) _ m _) ^
            Nat.card k + _ * _ = 0
        rw [ih]
        simp [Nat.card_pos.ne']
  have h1 := NT0349CompletedAnalytic.twistAtIterate_pred_ne_zero k u n
  apply h1
  apply Subtype.ext
  show ((NT0349CompletedAnalytic.twistAtIterate k u n n :
      Valued.integer (Level k n)) : Level k n) = 0
  rw [← piIterate_eq_twistAtIterate_coe]
  rw [thetaL_def] at h0
  rw [h0]
  exact hpi n

/-- The theta value lies in the Frobenius fixed field. -/
theorem thetaValue_mem_completedFrobeniusFixedField (u : k⟦X⟧ˣ) (n : ℕ) :
    thetaL k u n ∈ completedFrobeniusFixedField k n u⁻¹ :=
  mem_completedFrobeniusFixedField k n u⁻¹ _
    (NT0349CompletedAnalytic.thetaValue_field_frobenius_fixed k u n)

/-- `N(-theta) = uX` over the Laurent base: the norm of the negative theta
value in its Laurent adjoin is the changed uniformizer.  This is the
recovered reference's
`equalCharacteristicCompletedFrobenius_norm_neg_primeElement`. -/
theorem norm_neg_thetaValue (u : k⟦X⟧ˣ) (n : ℕ) :
    letI : FiniteDimensional k⸨X⸩
        ↥(IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n))) :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact thetaValue_isIntegral_laurent k u n)
    Algebra.norm k⸨X⸩
      (-(IntermediateField.AdjoinSimple.gen k⸨X⸩ (thetaL k u n) :
        ↥(IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n))))) =
      changedLaurentUniformizer k u := by
  have h := norm_neg_adjoin_generator (k⸨X⸩) (Level k n) (thetaL k u n)
    (thetaValue_isIntegral_laurent k u n)
  rw [thetaL_def, thetaValue_minpoly_laurent, changedLaurentPrim_coeff_zero] at h
  exact h

/-- `N(-root) = X` over the Laurent base, in the standard level field. -/
theorem norm_neg_root (n : ℕ) :
    letI : FiniteDimensional k⸨X⸩
        ↥(IntermediateField.adjoin k⸨X⸩ ({root k n} : Set (Level k n))) :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact root_isIntegral_laurent k n)
    Algebra.norm k⸨X⸩
      (-(IntermediateField.AdjoinSimple.gen k⸨X⸩ (root k n) :
        ↥(IntermediateField.adjoin k⸨X⸩ ({root k n} : Set (Level k n))))) =
      algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧) := by
  have h := norm_neg_adjoin_generator (k⸨X⸩) (Level k n) (root k n)
    (root_isIntegral_laurent k n)
  rw [root_minpoly_laurent, changedLaurentPrim_coeff_zero] at h
  rw [h, changedLaurentUniformizer, Units.val_one, one_mul]

end NormComputation

end NT0349ModelSide

namespace NT0349ModelSide

section HigherUnits

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The standard level field: the Laurent field generated by the chosen
primitive root inside the completed level. -/
@[reducible] noncomputable def modelLevelField (n : ℕ) :
    IntermediateField k⸨X⸩ (Level k n) :=
  IntermediateField.adjoin k⸨X⸩ ({root k n} : Set (Level k n))

/-- The standard level field has degree `(q-1)q^n` over the Laurent base. -/
theorem modelLevelField_finrank (n : ℕ) :
    Module.finrank k⸨X⸩ (modelLevelField k n) =
      (Nat.card k - 1) * Nat.card k ^ n := by
  have h := IntermediateField.adjoin.finrank (K := k⸨X⸩)
    (root_isIntegral_laurent k n)
  rw [root_minpoly_laurent, changedLaurentPrim_natDegree] at h
  exact h

instance modelLevelField_finiteDimensional (n : ℕ) :
    FiniteDimensional k⸨X⸩ (modelLevelField k n) := by
  unfold modelLevelField
  exact IntermediateField.finiteDimensional_adjoin (fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact root_isIntegral_laurent k n)

private instance adjoinTheta_finiteDimensional (u : k⟦X⟧ˣ) (n : ℕ) :
    FiniteDimensional k⸨X⸩
      ↥(IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n))) :=
  IntermediateField.finiteDimensional_adjoin (fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact thetaValue_isIntegral_laurent k u n)

/-- Coercion of the equality equivalence to the ambient field. -/
private theorem equivOfEq_coe_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] {S T : IntermediateField F E} (h : S = T) (x : S) :
    ((IntermediateField.equivOfEq h x : T) : E) = (x : E) := by
  subst h
  rfl

/-- For a unit whose inverse is congruent to `1` modulo `X^(n+1)`, the
Frobenius-lift fixed field is the standard level field. -/
theorem completedFrobeniusFixedField_eq_modelLevelField (u : k⟦X⟧ˣ) (n : ℕ)
    (hu : ∀ j < n + 1,
      PowerSeries.coeff j ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
        PowerSeries.coeff j (1 : k⟦X⟧)) :
    completedFrobeniusFixedField k n u⁻¹ = modelLevelField k n := by
  have hrootfix : completedFrobeniusLift k n u⁻¹ (root k n) = root k n :=
    completedFrobeniusLift_root_fixed_of_coeff_eq k n u⁻¹ hu
  have hle : modelLevelField k n ≤ completedFrobeniusFixedField k n u⁻¹ :=
    adjoin_le_completedFrobeniusFixedField k n u⁻¹ _ hrootfix
  have hfin : FiniteDimensional k⸨X⸩ ↥(completedFrobeniusFixedField k n u⁻¹) := by
    apply FiniteDimensional.of_finrank_pos
    rw [completedFrobeniusFixedField_finrank]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_card k))
      (pow_pos Nat.card_pos _)
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq hle
  rw [modelLevelField_finrank, completedFrobeniusFixedField_finrank]

/-- The unit-group norm map of the standard level field. -/
private noncomputable def modelNormUnits (n : ℕ) :
    (modelLevelField k n)ˣ →* (k⸨X⸩)ˣ :=
  Units.map (Algebra.norm k⸨X⸩)

private theorem modelNormUnits_apply_coe (n : ℕ) (y : (modelLevelField k n)ˣ) :
    ((modelNormUnits k n y : (k⸨X⸩)ˣ) : (k⸨X⸩)) =
      Algebra.norm k⸨X⸩ (y : modelLevelField k n) := rfl

/-- The norm subgroup of the standard level field over `k((X))`. -/
noncomputable def modelNormSubgroup (n : ℕ) : Subgroup (k⸨X⸩)ˣ :=
  (modelNormUnits k n).range

/-- The Laurent field's uniformizer `X` as a field unit. -/
noncomputable def modelUniformizer : (k⸨X⸩)ˣ :=
  Units.mk0 (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧)) (by
    intro h0
    apply PowerSeries.X_ne_zero (R := k)
    apply IsFractionRing.injective k⟦X⟧ k⸨X⸩
    exact h0.trans (map_zero _).symm)

/-- The changed Laurent uniformizer `uX` is nonzero. -/
private theorem changedLaurentUniformizer_ne_zero (u : k⟦X⟧ˣ) :
    changedLaurentUniformizer k u ≠ 0 := by
  intro h0
  apply mul_ne_zero (Units.ne_zero u) (PowerSeries.X_ne_zero (R := k))
  apply IsFractionRing.injective k⟦X⟧ k⸨X⸩
  exact h0.trans (map_zero _).symm

/-- The changed uniformizer `uX` as a Laurent-field unit. -/
private noncomputable def modelChangedUnit (u : k⟦X⟧ˣ) : (k⸨X⸩)ˣ :=
  Units.mk0 (changedLaurentUniformizer k u) (changedLaurentUniformizer_ne_zero k u)

/-- The Laurent image of a power-series unit, as a Laurent-field unit. -/
private noncomputable def laurentUnitOf (a : k⟦X⟧ˣ) : (k⸨X⸩)ˣ :=
  Units.map (algebraMap k⟦X⟧ k⸨X⸩).toMonoidHom a

/-- The negative adjoin generator of the root is a unit whose norm is `X`. -/
private theorem norm_neg_root_modelLevelField (n : ℕ) :
    Algebra.norm k⸨X⸩
      (-(IntermediateField.AdjoinSimple.gen k⸨X⸩ (root k n) :
        modelLevelField k n)) =
      algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧) :=
  norm_neg_root k n

/-- The level iterate of zero is zero. -/
private theorem levelIterate_zero (n : ℕ) (m : ℕ) :
    levelIterate k n m (0 : Level k n) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (levelIterate k n m (0 : Level k n)) ^ Nat.card k +
        levelUniformizer k n * levelIterate k n m (0 : Level k n) = 0
      rw [ih]
      simp [Nat.card_pos.ne']

/-- The chosen root is nonzero. -/
private theorem root_ne_zero (n : ℕ) : root k n ≠ 0 := by
  intro h0
  have h := root_not_torsion_pred k n
  rw [h0, levelIterate_zero] at h
  exact h rfl

/-- The negative adjoin generator is nonzero. -/
private theorem neg_gen_ne_zero (n : ℕ) :
    -(IntermediateField.AdjoinSimple.gen k⸨X⸩ (root k n) :
      modelLevelField k n) ≠ 0 := by
  intro h0
  apply root_ne_zero k n
  apply neg_eq_zero.mp
  have hc := congrArg (fun x : modelLevelField k n => (x : Level k n)) h0
  change ((-IntermediateField.AdjoinSimple.gen k⸨X⸩ (root k n) :
      modelLevelField k n) : Level k n) = 0 at hc
  exact hc

/-- The uniformizer `X` is a norm from the standard level field. -/
theorem modelUniformizer_mem_modelNormSubgroup (n : ℕ) :
    modelUniformizer k ∈ modelNormSubgroup k n := by
  unfold modelNormSubgroup
  refine MonoidHom.mem_range.mpr ⟨Units.mk0 _ (neg_gen_ne_zero k n), Units.ext ?_⟩
  show ((modelNormUnits k n) (Units.mk0 _ (neg_gen_ne_zero k n)) : (k⸨X⸩)) =
    (modelUniformizer k : (k⸨X⸩))
  rw [modelNormUnits_apply_coe]
  exact norm_neg_root_modelLevelField k n

/-- The changed uniformizer `uX` is a norm from the standard level field
whenever `u⁻¹ ≡ 1 mod X^(n+1)`. -/
theorem changedUniformizer_mem_modelNormSubgroup (u : k⟦X⟧ˣ) (n : ℕ)
    (hu : ∀ j < n + 1,
      PowerSeries.coeff j ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = PowerSeries.coeff j (1 : k⟦X⟧)) :
    modelChangedUnit k u ∈ modelNormSubgroup k n := by
  have hEQ : IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n)) =
      modelLevelField k n :=
    (completedFrobeniusFixedField_eq_adjoin_thetaValue k u n).symm.trans
      (completedFrobeniusFixedField_eq_modelLevelField k u n hu)
  let θr : modelLevelField k n :=
    ⟨thetaL k u n, hEQ ▸ IntermediateField.mem_adjoin_simple_self k⸨X⸩ _⟩
  have hnorm : Algebra.norm k⸨X⸩ (-θr) = changedLaurentUniformizer k u := by
    have h0 := norm_neg_thetaValue k u n
    have h1 := Algebra.norm_eq_of_algEquiv
      (IntermediateField.equivOfEq hEQ)
      (-(IntermediateField.AdjoinSimple.gen k⸨X⸩ (thetaL k u n) :
        IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n))))
    have h2 : (IntermediateField.equivOfEq hEQ)
        (-(IntermediateField.AdjoinSimple.gen k⸨X⸩ (thetaL k u n) :
          IntermediateField.adjoin k⸨X⸩ ({thetaL k u n} : Set (Level k n)))) =
        -θr := by
      apply Subtype.ext
      rw [equivOfEq_coe_apply]
      rfl
    rw [h2] at h1
    rw [h0] at h1
    exact h1
  have hne : (-θr : modelLevelField k n) ≠ 0 := by
    intro h0
    apply thetaL_ne_zero k u n
    apply neg_eq_zero.mp
    have hc := congrArg (fun x : modelLevelField k n => (x : Level k n)) h0
    change ((-θr : modelLevelField k n) : Level k n) = 0 at hc
    exact hc
  unfold modelNormSubgroup
  refine MonoidHom.mem_range.mpr ⟨Units.mk0 _ hne, Units.ext ?_⟩
  show ((modelNormUnits k n) (Units.mk0 _ hne) : (k⸨X⸩)) =
    (modelChangedUnit k u : (k⸨X⸩))
  rw [modelNormUnits_apply_coe]
  exact hnorm

/-- Higher units are norms from the standard level field: a power-series
unit whose inverse is congruent to `1` modulo `X^(n+1)` is, as a Laurent
unit, a norm from the standard level field. -/
theorem higherUnit_mem_modelNormSubgroup (u : k⟦X⟧ˣ) (n : ℕ)
    (hu : ∀ j < n + 1,
      PowerSeries.coeff j ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = PowerSeries.coeff j (1 : k⟦X⟧)) :
    laurentUnitOf k u ∈ modelNormSubgroup k n := by
  have h1 := changedUniformizer_mem_modelNormSubgroup k u n hu
  have h2 := modelUniformizer_mem_modelNormSubgroup k n
  have h3 := (modelNormSubgroup k n).mul_mem h1
    ((modelNormSubgroup k n).inv_mem h2)
  have heq : modelChangedUnit k u * (modelUniformizer k)⁻¹ = laurentUnitOf k u := by
    apply Units.ext
    show changedLaurentUniformizer k u *
        (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧))⁻¹ =
      algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧)
    rw [changedLaurentUniformizer, map_mul]
    exact mul_div_cancel_right₀ _ (by
      intro h0
      apply PowerSeries.X_ne_zero (R := k)
      apply IsFractionRing.injective k⟦X⟧ k⸨X⸩
      exact h0.trans (map_zero _).symm)
  rw [← heq]
  exact h3

end HigherUnits

end NT0349ModelSide

namespace NT0349ModelSide

section GaloisSetup

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The completed iterate polynomial is the generic Lubin–Tate polynomial
iterate at the completed uniformizer. -/
private theorem iteratePolynomial_eq_piPolynomialIterate (n : ℕ) :
    iteratePolynomial k n =
      NT0349CompletedBracketAdjoin.piPolynomialIterate (Nat.card k) (t k) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      show (iteratePolynomial k m) ^ Nat.card k +
          Polynomial.C (t k) * iteratePolynomial k m =
        (NT0349CompletedBracketAdjoin.piPolynomialIterate (Nat.card k) (t k) m) ^
          Nat.card k +
        Polynomial.C (t k) *
          NT0349CompletedBracketAdjoin.piPolynomialIterate (Nat.card k) (t k) m
      rw [ih]

/-- The completed primitive polynomial is the generic primitive polynomial
at the completed uniformizer. -/
private theorem primitivePolynomial_eq (n : ℕ) :
    primitivePolynomial k n =
      NT0349CompletedBracketAdjoin.primitivePolynomial (Nat.card k) (t k) n := by
  unfold primitivePolynomial NT0349CompletedBracketAdjoin.primitivePolynomial
  rw [iteratePolynomial_eq_piPolynomialIterate]

/-- The `u = 1` changed completed polynomial is the standard primitive
polynomial. -/
private theorem changedCompletedPrim_one (n : ℕ) :
    changedCompletedPrim k 1 n = primitivePolynomial k n := by
  have hu1 : ((mappedUnit k 1 : (AlgebraicClosure k)⟦X⟧ˣ) :
      (AlgebraicClosure k)⟦X⟧) = 1 := by
    rw [mappedUnit_coe, Units.val_one, map_one]
  have hparam : ((mappedUnit k 1 : (AlgebraicClosure k)⟦X⟧ˣ) :
      (AlgebraicClosure k)⟦X⟧) * PowerSeries.X = PowerSeries.X := by
    rw [hu1, one_mul]
  rw [changedCompletedPrim, hparam, cpPrim_map, primitivePolynomial_eq]
  congr 1
  show (algebraMap (AlgebraicClosure k)⟦X⟧ (Base k)) PowerSeries.X = t k
  show (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure k)) PowerSeries.X =
    HahnSeries.single 1 (1 : AlgebraicClosure k)
  exact HahnSeries.ofPowerSeries_X

/-- The `u = 1` changed Laurent polynomial base-changes to the completed
primitive polynomial. -/
private theorem changedLaurentPrim_one_map_base (n : ℕ) :
    (changedLaurentPrim k 1 n).map
        (NT0349CompletedLaurentFrobenius.baseMap k) =
      primitivePolynomial k n := by
  rw [changedLaurentPrim_map_baseMap, changedCompletedPrim_one]

/-- The standard changed Laurent polynomial, mapped to the completed level,
coincides with the completed primitive polynomial. -/
private theorem changedLaurentPrim_one_map_level (n : ℕ) :
    (changedLaurentPrim k 1 n).map (algebraMap k⸨X⸩ (Level k n)) =
      (primitivePolynomial k n).map (algebraMap (Base k) (Level k n)) := by
  calc (changedLaurentPrim k 1 n).map (algebraMap k⸨X⸩ (Level k n))
      = ((changedLaurentPrim k 1 n).map
          (NT0349CompletedLaurentFrobenius.baseMap k)).map
          (algebraMap (Base k) (Level k n)) := by
        rw [laurentLevelAlgebraMap_eq, ← Polynomial.map_map]
    _ = (primitivePolynomial k n).map (algebraMap (Base k) (Level k n)) := by
        rw [changedLaurentPrim_one_map_base]

/-- The coefficient embedding lands in the Laurent algebra image. -/
private theorem coefficientHom_mem_algebraMap_range (n : ℕ) (c : k) :
    coefficientHom k n c ∈
      (algebraMap k⸨X⸩ (Level k n)).range := by
  refine ⟨algebraMap k k⸨X⸩ c, ?_⟩
  rw [laurentLevelAlgebraMap_eq]
  have hL : ∀ x : AlgebraicClosure k,
      (algebraMap (AlgebraicClosure k) (Base k)) x = HahnSeries.C x :=
    fun x => LaurentSeries.algebraMap_apply _ x
  have hR : ∀ x : k, (algebraMap k k⸨X⸩) x = HahnSeries.C x :=
    fun x => LaurentSeries.algebraMap_apply _ x
  have hid : ∀ x : AlgebraicClosure k,
      (algebraMap (AlgebraicClosure k) (AlgebraicClosure k)) x = x :=
    fun x => rfl
  show ((algebraMap (Base k) (Level k n)).comp
      (NT0349CompletedLaurentFrobenius.baseMap k)) (algebraMap k k⸨X⸩ c) =
    ((algebraMap (Base k) (Level k n)).comp
      ((algebraMap (AlgebraicClosure k) (Base k)).comp
        (algebraMap k (AlgebraicClosure k)))) c
  simp only [RingHom.comp_apply, hid, hL, hR]
  congr 1
  apply HahnSeries.ext
  funext m
  change (HahnSeries.map (HahnSeries.C c) (algebraMap k (AlgebraicClosure k))).coeff m =
    (HahnSeries.C (algebraMap k (AlgebraicClosure k) c)).coeff m
  rw [HahnSeries.map_coeff]
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp [HahnSeries.C_apply, HahnSeries.coeff_single]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single, hm, Ne.symm hm]

/-- Unit-parameter roots lie in the standard level field. -/
theorem unitParameterRoot_mem_modelLevelField (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    unitParameterRoot k n a ∈ modelLevelField k n := by
  have hmem : unitParameterRoot k n a ∈
      Algebra.adjoin k⸨X⸩ ({root k n} : Set (Level k n)) := by
    unfold unitParameterRoot
    apply NT0349CompletedBracketAdjoin.bracket_mem_adjoin
    · rw [levelUniformizer_eq_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    · intro c
      obtain ⟨b, hb⟩ := coefficientHom_mem_algebraMap_range k n c
      rw [← hb]
      exact Subalgebra.algebraMap_mem _ _
  have hset : Algebra.adjoin k⸨X⸩ ({root k n} : Set (Level k n)) =
      (modelLevelField k n).toSubalgebra := by
    rw [modelLevelField,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (root_isIntegral_laurent k n).isAlgebraic]
  rw [hset] at hmem
  exact hmem

/-- Every root of the standard primitive polynomial in the completed level
is a unit-parameter bracket of the chosen root. -/
private theorem mem_rootSet_iff_mem_range_unitParameterRoot (n : ℕ) :
    ∀ x : Level k n,
      x ∈ (primitivePolynomial k n).rootSet (Level k n) →
      x ∈ Set.range (unitParameterRoot k n) := by
  intro x hx
  have hsurj := NT0349CompletedRootFamilyGeneration.root_family_surjective_of_degree
    (primitivePolynomial k n)
    (NT0349CompletedBracketAdjoin.UnitParameter k n)
    (unitParameterRoot k n)
    (unitParameterRoot_mem_rootSet k n)
    (unitParameterRoot_injective k n)
    (by rw [NT0349CompletedBracketAdjoin.unitParameter_natCard,
        (primitivePolynomial_monic_natDegree k n).2])
  obtain ⟨a, ha⟩ := hsurj ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end GaloisSetup

end NT0349ModelSide

namespace NT0349ModelSide

section GaloisAbelian

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The coefficient embedding into the completed level factors through the
Laurent base, pointwise. -/
private theorem coefficientHom_apply (n : ℕ) (c : k) :
    coefficientHom k n c =
      algebraMap k⸨X⸩ (Level k n) (algebraMap k k⸨X⸩ c) := by
  rw [laurentLevelAlgebraMap_eq]
  have hL : ∀ x : AlgebraicClosure k,
      (algebraMap (AlgebraicClosure k) (Base k)) x = HahnSeries.C x :=
    fun x => LaurentSeries.algebraMap_apply _ x
  have hR : ∀ x : k, (algebraMap k k⸨X⸩) x = HahnSeries.C x :=
    fun x => LaurentSeries.algebraMap_apply _ x
  have hid : ∀ x : AlgebraicClosure k,
      (algebraMap (AlgebraicClosure k) (AlgebraicClosure k)) x = x :=
    fun x => rfl
  show ((algebraMap (Base k) (Level k n)).comp
      ((algebraMap (AlgebraicClosure k) (Base k)).comp
        (algebraMap k (AlgebraicClosure k)))) c =
    ((algebraMap (Base k) (Level k n)).comp
      (NT0349CompletedLaurentFrobenius.baseMap k)) (algebraMap k k⸨X⸩ c)
  simp only [RingHom.comp_apply, hid, hL, hR]
  congr 1
  apply HahnSeries.ext
  funext m
  change (HahnSeries.C (algebraMap k (AlgebraicClosure k) c)).coeff m =
    (HahnSeries.map (HahnSeries.C c) (algebraMap k (AlgebraicClosure k))).coeff m
  rw [HahnSeries.map_coeff]
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp [HahnSeries.C_apply, HahnSeries.coeff_single]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single, hm, Ne.symm hm]

/-- Evaluation of the iterate polynomial over the Laurent base inside the
completed level is the level iterate. -/
private theorem aeval_piPolynomialIterate_level (n i : ℕ) (x : Level k n) :
    Polynomial.aeval x
      (NT0349CompletedBracketAdjoin.piPolynomialIterate (Nat.card k)
        (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧)) i) =
      NT0349CompletedBracketAdjoin.piIterate (Nat.card k)
        (levelUniformizer k n) i x := by
  have ht : (algebraMap k⸨X⸩ (Level k n))
      (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧)) = levelUniformizer k n :=
    (levelUniformizer_eq_algebraMap k n).symm
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, piPolynomialIterate_map_field, ht,
    NT0349CompletedBracketAdjoin.eval_piPolynomialIterate]

/-- The Lubin–Tate bracket polynomial over the Laurent base, for a unit
power series. -/
private noncomputable def modelBracketPolynomial (n : ℕ) (a : PowerSeries k) :
    Polynomial (k⸨X⸩) :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (algebraMap k k⸨X⸩ (PowerSeries.coeff i a)) *
      NT0349CompletedBracketAdjoin.piPolynomialIterate (Nat.card k)
        (algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.X : k⟦X⟧)) i

/-- Evaluation of the bracket polynomial in the completed level is the
analytic bracket. -/
private theorem aeval_modelBracketPolynomial (n : ℕ) (a : PowerSeries k)
    (x : Level k n) :
    Polynomial.aeval x (modelBracketPolynomial k n a) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
        (levelUniformizer k n) (n + 1) a x := by
  unfold modelBracketPolynomial NT0349CompletedBracketAdjoin.bracket
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, Polynomial.aeval_C, coefficientHom_apply,
    aeval_piPolynomialIterate_level]

/-- The Lubin–Tate iterate derivative over a coefficient power-series ring
of characteristic `p0` with `p0 ∣ q`. -/
private theorem cpIterate_derivative {F : Type*} [Field F] (p0 : ℕ)
    [CharP F p0] (q : ℕ) (hq0 : p0 ∣ q) (t : F⟦X⟧) (n : ℕ) :
    (cpIterate q t n).derivative = Polynomial.C (t ^ n) := by
  induction n with
  | zero => simp [cpIterate]
  | succ m ih =>
      have hq : ((q : ℕ) : F⟦X⟧) = 0 := by
        have h0 : ((q : ℕ) : F) = 0 :=
          (CharP.cast_eq_zero_iff F p0 q).mpr hq0
        have h1 := map_natCast (algebraMap F F⟦X⟧) q
        rw [h0, map_zero] at h1
        exact h1.symm
      unfold cpIterate
      rw [Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, ih]
      have hz : Polynomial.C (((q : ℕ) : F⟦X⟧)) = 0 := by
        rw [hq]
        exact Polynomial.C_0
      rw [hz]
      simp only [zero_mul, zero_add]
      rw [← Polynomial.C_mul]
      congr 1
      exact (mul_comm _ _).trans (pow_succ _ _).symm

/-- The derivative of the changed integral primitive polynomial is
nonzero. -/
private theorem changedIntegralPrim_derivative_ne_zero (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedIntegralPrim k u n).derivative ≠ 0 := by
  letI := Fintype.ofFinite k
  obtain ⟨p0, hc0, n0, hprime, hcard⟩ := FiniteField.card' k
  letI := hc0
  have hdvd : p0 ∣ Nat.card k := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self p0 (n0.property.ne')
  have hq1 : ((Nat.card k - 1 : ℕ) : k⟦X⟧) = -1 := by
    have h0 : ((Nat.card k : ℕ) : k⟦X⟧) = 0 := by
      have h0' : ((Nat.card k : ℕ) : k) = 0 :=
        (CharP.cast_eq_zero_iff k p0 (Nat.card k)).mpr hdvd
      have h1 := map_natCast (algebraMap k k⟦X⟧) (Nat.card k)
      rw [h0', map_zero] at h1
      exact h1.symm
    rw [Nat.cast_sub (Nat.one_le_of_lt (one_lt_card k)), h0]
    ring
  have hder : (changedIntegralPrim k u n).derivative =
      Polynomial.C ((-1 : k⟦X⟧)) *
        (cpIterate (Nat.card k) ((u : k⟦X⟧) * PowerSeries.X) n) ^
          (Nat.card k - 1 - 1) *
        Polynomial.C (((u : k⟦X⟧) * PowerSeries.X) ^ n) := by
    unfold changedIntegralPrim cpPrim
    rw [Polynomial.derivative_add, Polynomial.derivative_pow,
      cpIterate_derivative p0 (Nat.card k) hdvd, Polynomial.derivative_C]
    rw [hq1]
    simp
  rw [hder]
  have hP : (cpIterate (Nat.card k) ((u : k⟦X⟧) * PowerSeries.X) n) ^
      (Nat.card k - 1 - 1) ≠ 0 :=
    pow_ne_zero _ (cpIterate_monic_natDegree (Nat.card k) (one_lt_card k)
      ((u : k⟦X⟧) * PowerSeries.X) n).1.ne_zero
  have hC : Polynomial.C (((u : k⟦X⟧) * PowerSeries.X) ^ n : k⟦X⟧) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact pow_ne_zero _ (mul_ne_zero (Units.ne_zero u) (PowerSeries.X_ne_zero))
  exact mul_ne_zero (mul_ne_zero (by simp) hP) hC

/-- The changed Laurent primitive polynomial is separable. -/
theorem changedLaurentPrim_separable (u : k⟦X⟧ˣ) (n : ℕ) :
    (changedLaurentPrim k u n).Separable := by
  rw [Polynomial.separable_iff_derivative_ne_zero
    (changedLaurentPrim_irreducible k u n)]
  rw [changedLaurentPrim, Polynomial.derivative_map]
  intro h0
  apply changedIntegralPrim_derivative_ne_zero k u n
  apply Polynomial.map_injective (algebraMap k⟦X⟧ k⸨X⸩)
    (IsFractionRing.injective k⟦X⟧ k⸨X⸩)
  rw [h0, Polynomial.map_zero]

/-- The power basis of the standard level field over the Laurent base. -/
private noncomputable def modelPowerBasis (n : ℕ) :
    PowerBasis k⸨X⸩ (modelLevelField k n) :=
  IntermediateField.adjoin.powerBasis (root_isIntegral_laurent k n)

private theorem modelPowerBasis_gen (n : ℕ) :
    (modelPowerBasis k n).gen =
      IntermediateField.AdjoinSimple.gen k⸨X⸩ (root k n) :=
  IntermediateField.adjoin.powerBasis_gen _

/-- The unit-parameter bracket point of the standard level field. -/
private noncomputable def unitParameterLevelPoint (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) : modelLevelField k n :=
  ⟨unitParameterRoot k n a, unitParameterRoot_mem_modelLevelField k n a⟩

/-- The unit-parameter point, as a level-field element, is a root of the
standard changed polynomial. -/
private theorem aeval_unitParameterRoot (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    Polynomial.aeval (unitParameterRoot k n a) (changedLaurentPrim k 1 n) = 0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, changedLaurentPrim_one_map_level]
  exact unitParameterRoot_isRoot k n a

/-- The unit-parameter point is a root of the generator's minimal
polynomial inside the standard level field. -/
private theorem aeval_unitParameterLevelPoint (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    Polynomial.aeval (unitParameterLevelPoint k n a)
      (minpoly k⸨X⸩ (modelPowerBasis k n).gen) = 0 := by
  have hgen : minpoly k⸨X⸩ (modelPowerBasis k n).gen =
      minpoly k⸨X⸩ (root k n) := by
    rw [modelPowerBasis_gen, IntermediateField.minpoly_gen]
  rw [hgen, root_minpoly_laurent]
  apply ZeroMemClass.coe_eq_zero.mp
  show ((Polynomial.aeval (unitParameterLevelPoint k n a)
      (changedLaurentPrim k 1 n) : modelLevelField k n) : Level k n) = 0
  rw [show (unitParameterLevelPoint k n a : modelLevelField k n) =
      (⟨unitParameterRoot k n a,
        unitParameterRoot_mem_modelLevelField k n a⟩ :
        (modelLevelField k n).toSubalgebra) from rfl,
    Polynomial.coe_aeval_mk_apply]
  exact aeval_unitParameterRoot k n a

/-- The Lubin–Tate endomorphism attached to a unit parameter is
bijective. -/
private theorem unitParameterAlgHom_bijective (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    Function.Bijective ((modelPowerBasis k n).lift (unitParameterLevelPoint k n a)
      (aeval_unitParameterLevelPoint k n a)) := by
  have hinj : Function.Injective ((modelPowerBasis k n).lift
      (unitParameterLevelPoint k n a) (aeval_unitParameterLevelPoint k n a)) :=
    RingHom.injective ((modelPowerBasis k n).lift (unitParameterLevelPoint k n a)
      (aeval_unitParameterLevelPoint k n a)).toRingHom
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The Lubin–Tate automorphism of the standard level field attached to a
unit parameter. -/
private noncomputable def unitParameterAlgEquiv (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    modelLevelField k n ≃ₐ[k⸨X⸩] modelLevelField k n :=
  AlgEquiv.ofBijective _ (unitParameterAlgHom_bijective k n a)

/-- The Lubin–Tate automorphism sends the generator to the unit-parameter
bracket point. -/
private theorem unitParameterAlgEquiv_gen (n : ℕ)
    (a : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    unitParameterAlgEquiv k n a (modelPowerBasis k n).gen =
      unitParameterLevelPoint k n a := by
  show (AlgEquiv.ofBijective ((modelPowerBasis k n).lift (unitParameterLevelPoint k n a)
      (aeval_unitParameterLevelPoint k n a)) _)
      (modelPowerBasis k n).gen = _
  rw [AlgEquiv.ofBijective_apply]
  exact PowerBasis.lift_gen _ _ _

/-- The unit-parameter automorphism assignment is injective. -/
private theorem unitParameterAlgEquiv_injective (n : ℕ) :
    Function.Injective (unitParameterAlgEquiv k n) := by
  intro a b hab
  have h : ((unitParameterAlgEquiv k n a) (modelPowerBasis k n).gen :
      Level k n) =
      ((unitParameterAlgEquiv k n b) (modelPowerBasis k n).gen : Level k n) :=
    congrArg (fun σ => ((σ (modelPowerBasis k n).gen :
      modelLevelField k n) : Level k n)) hab
  rw [unitParameterAlgEquiv_gen, unitParameterAlgEquiv_gen] at h
  exact unitParameterRoot_injective k n h

/-- The standard level field is Galois over the Laurent base: the
unit-parameter automorphisms exhaust the automorphism group by
cardinality. -/
theorem modelLevelField_isGalois (n : ℕ) :
    IsGalois k⸨X⸩ (modelLevelField k n) := by
  apply IsGalois.of_card_aut_eq_finrank
  have hlow : (Nat.card k - 1) * Nat.card k ^ n ≤
      Nat.card (modelLevelField k n ≃ₐ[k⸨X⸩] modelLevelField k n) := by
    rw [← NT0349CompletedBracketAdjoin.unitParameter_natCard]
    exact Nat.card_le_card_of_injective _
      (unitParameterAlgEquiv_injective k n)
  have hup : Nat.card (modelLevelField k n ≃ₐ[k⸨X⸩] modelLevelField k n) ≤
      (Nat.card k - 1) * Nat.card k ^ n := by
    have hinj : Function.Injective
        (fun σ : modelLevelField k n ≃ₐ[k⸨X⸩] modelLevelField k n =>
          ((modelLevelField k n).val.comp
            (σ : modelLevelField k n →ₐ[k⸨X⸩] modelLevelField k n) :
            modelLevelField k n →ₐ[k⸨X⸩] Level k n)) := by
      intro σ τ hστ
      apply AlgEquiv.ext
      intro x
      have h := DFunLike.congr_fun hστ x
      have h' : ((modelLevelField k n).val (σ x) : Level k n) =
          (modelLevelField k n).val (τ x) := by
        simpa using h
      exact (modelLevelField k n).val.injective h'
    have hcard := Nat.card_le_card_of_injective _ hinj
    have hbound := IntermediateField.card_algHom_adjoin_integral (k⸨X⸩)
      (root_isIntegral_laurent k n)
      (by
        show (minpoly k⸨X⸩ (root k n)).Separable
        rw [root_minpoly_laurent]
        exact changedLaurentPrim_separable k 1 n)
      (by
        rw [root_minpoly_laurent, changedLaurentPrim_one_map_level]
        exact Polynomial.SplittingField.splits _)
    rw [root_minpoly_laurent, changedLaurentPrim_natDegree] at hbound
    have hcast : Nat.card (modelLevelField k n →ₐ[k⸨X⸩] Level k n) =
        Nat.card ((IntermediateField.adjoin k⸨X⸩
          ({root k n} : Set (Level k n))) →ₐ[k⸨X⸩] Level k n) := rfl
    rw [hcast, hbound] at hcard
    exact hcard
  rw [modelLevelField_finrank]
  exact le_antisymm hup hlow

/-- The bracket over the completed level is equivariant under Laurent-base
algebra homomorphisms. -/
private theorem map_bracket (n : ℕ) (a : PowerSeries k)
    (σ : Level k n →ₐ[k⸨X⸩] Level k n) (x : Level k n) :
    σ (NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
        (levelUniformizer k n) (n + 1) a x) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
        (levelUniformizer k n) (n + 1) a (σ x) := by
  unfold NT0349CompletedBracketAdjoin.bracket
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  congr 1
  · rw [coefficientHom_apply]
    exact AlgHom.commutes σ _
  · rw [← aeval_piPolynomialIterate_level, ← aeval_piPolynomialIterate_level]
    rw [← Polynomial.aeval_algHom_apply]

/-- The unit-parameter point evaluated through an automorphism. -/
private theorem unitParameterAlgEquiv_point (n : ℕ)
    (a b : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    ((unitParameterAlgEquiv k n a (unitParameterLevelPoint k n b) :
        modelLevelField k n) : Level k n) =
      NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
        (levelUniformizer k n) (n + 1)
        ((NT0349CompletedBracketAdjoin.unitParameterUnit n b : PowerSeries k))
        (unitParameterRoot k n a) := by
  let sb : PowerSeries k :=
    (NT0349CompletedBracketAdjoin.unitParameterUnit n b : PowerSeries k)
  have hrepr : unitParameterLevelPoint k n b =
      Polynomial.aeval (modelPowerBasis k n).gen
        (modelBracketPolynomial k n sb) := by
    apply Subtype.ext
    show (unitParameterRoot k n b : Level k n) =
      ((Polynomial.aeval (modelPowerBasis k n).gen
        (modelBracketPolynomial k n sb) : modelLevelField k n) : Level k n)
    have hval : ((Polynomial.aeval (modelPowerBasis k n).gen
        (modelBracketPolynomial k n sb) : modelLevelField k n) : Level k n) =
      Polynomial.aeval (root k n) (modelBracketPolynomial k n sb) := by
      show (modelLevelField k n).val (Polynomial.aeval (modelPowerBasis k n).gen
        (modelBracketPolynomial k n sb)) = _
      rw [← Polynomial.aeval_algHom_apply (modelLevelField k n).val]
      congr 1
    rw [hval, aeval_modelBracketPolynomial]
    rfl
  rw [hrepr]
  show (modelLevelField k n).val ((unitParameterAlgEquiv k n a)
      (Polynomial.aeval (modelPowerBasis k n).gen
        (modelBracketPolynomial k n sb))) = _
  rw [← Polynomial.aeval_algHom_apply (unitParameterAlgEquiv k n a)]
  rw [unitParameterAlgEquiv_gen]
  show (modelLevelField k n).val (Polynomial.aeval (unitParameterLevelPoint k n a)
      (modelBracketPolynomial k n sb)) = _
  rw [← Polynomial.aeval_algHom_apply (modelLevelField k n).val]
  rw [show (modelLevelField k n).val (unitParameterLevelPoint k n a) =
      unitParameterRoot k n a from rfl]
  rw [aeval_modelBracketPolynomial]

/-- The Lubin–Tate automorphisms commute. -/
private theorem unitParameterAlgEquiv_mul_comm (n : ℕ)
    (a b : NT0349CompletedBracketAdjoin.UnitParameter k n) :
    unitParameterAlgEquiv k n a * unitParameterAlgEquiv k n b =
      unitParameterAlgEquiv k n b * unitParameterAlgEquiv k n a := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨P, rfl⟩ := (modelPowerBasis k n).exists_eq_aeval' x
  rw [← Polynomial.aeval_algHom_apply (unitParameterAlgEquiv k n a * unitParameterAlgEquiv k n b),
    ← Polynomial.aeval_algHom_apply (unitParameterAlgEquiv k n b * unitParameterAlgEquiv k n a)]
  have hgen : (unitParameterAlgEquiv k n a * unitParameterAlgEquiv k n b)
      (modelPowerBasis k n).gen =
      (unitParameterAlgEquiv k n b * unitParameterAlgEquiv k n a)
        (modelPowerBasis k n).gen := by
    apply Subtype.ext
    show (((unitParameterAlgEquiv k n a) * (unitParameterAlgEquiv k n b))
        (modelPowerBasis k n).gen : Level k n) =
      (((unitParameterAlgEquiv k n b) * (unitParameterAlgEquiv k n a))
        (modelPowerBasis k n).gen : Level k n)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      unitParameterAlgEquiv_gen, unitParameterAlgEquiv_gen,
      unitParameterAlgEquiv_point, unitParameterAlgEquiv_point]
    rw [show unitParameterRoot k n a =
        NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
          (levelUniformizer k n) (n + 1)
          ((NT0349CompletedBracketAdjoin.unitParameterUnit n a : PowerSeries k))
          (root k n) from rfl,
      show unitParameterRoot k n b =
        NT0349CompletedBracketAdjoin.bracket (Nat.card k) (coefficientHom k n)
          (levelUniformizer k n) (n + 1)
          ((NT0349CompletedBracketAdjoin.unitParameterUnit n b : PowerSeries k))
          (root k n) from rfl]
    rw [← NT0349CompletedBracketAdjoin.bracket_mul_of_torsion _ _ _ _ _ _
        (root_bracket_torsion k n),
      ← NT0349CompletedBracketAdjoin.bracket_mul_of_torsion _ _ _ _ _ _
        (root_bracket_torsion k n),
      mul_comm]
  rw [hgen]

/-- The standard level field is an abelian Galois extension of the Laurent
base. -/
theorem modelLevelField_isAbelianGalois (n : ℕ) :
    IsAbelianGalois k⸨X⸩ (modelLevelField k n) := by
  haveI := modelLevelField_isGalois k n
  have hsurj : Function.Surjective (unitParameterAlgEquiv k n) := by
    have h1 : Nat.card (modelLevelField k n ≃ₐ[k⸨X⸩] modelLevelField k n) =
        Nat.card (NT0349CompletedBracketAdjoin.UnitParameter k n) := by
      rw [NT0349CompletedBracketAdjoin.unitParameter_natCard]
      have hg := IsGalois.card_aut_eq_finrank k⸨X⸩ (modelLevelField k n)
      rw [modelLevelField_finrank] at hg
      exact hg
    exact ((Nat.bijective_iff_injective_and_card (unitParameterAlgEquiv k n)).mpr
      ⟨unitParameterAlgEquiv_injective k n, h1.symm⟩).2
  have hcomm : ∀ σ τ : Gal(↥(modelLevelField k n)/k⸨X⸩), σ * τ = τ * σ := by
    intro σ τ
    obtain ⟨a, rfl⟩ := hsurj σ
    obtain ⟨b, rfl⟩ := hsurj τ
    exact unitParameterAlgEquiv_mul_comm k n a b
  haveI : IsMulCommutative Gal(↥(modelLevelField k n)/k⸨X⸩) := ⟨⟨hcomm⟩⟩
  exact ⟨⟩

end GaloisAbelian

end NT0349ModelSide

namespace NT0349ModelSide

section ModelAssembly

variable (k : Type*) [Field k] [Finite k]

open NT0349CompletedActualGeneration

/-- The principal units of the power-series ring at level `m`: units
congruent to `1` modulo `X^m`. -/
def powerSeriesPrincipalUnits (m : ℕ) : Subgroup (k⟦X⟧ˣ) where
  carrier := {u | ((u : k⟦X⟧) - 1) ∈ Ideal.span {PowerSeries.X ^ m}}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_setOf_eq] at *
    rw [show (((a * b : k⟦X⟧ˣ) : k⟦X⟧) - 1) =
        (((a : k⟦X⟧ˣ) : k⟦X⟧) - 1) * ((b : k⟦X⟧ˣ) : k⟦X⟧) +
          (((b : k⟦X⟧ˣ) : k⟦X⟧) - 1) by
      rw [Units.val_mul]
      ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) hb
  inv_mem' := by
    intro a ha
    rw [Set.mem_setOf_eq] at *
    rw [show (((a⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) - 1) =
        -(((a⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * (((a : k⟦X⟧ˣ) : k⟦X⟧) - 1)) by
      have hmul : ((a⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * (a : k⟦X⟧) = 1 := by
        exact_mod_cast Units.inv_mul a
      linear_combination hmul]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ ha)

/-- The level-`m` principal units of the Laurent model. -/
noncomputable def modelPrincipalUnits (m : ℕ) : Subgroup (k⸨X⸩)ˣ :=
  (powerSeriesPrincipalUnits k m).map
    (Units.map (algebraMap k⟦X⟧ k⸨X⸩).toMonoidHom)

/-- The `1 + X^m * g` Laurent units with `0 < m` are model principal
units. -/
theorem one_add_X_pow_mul_mem_modelPrincipalUnits (m : ℕ) (hm : 0 < m) (g : k⟦X⟧)
    (u : (k⸨X⸩)ˣ)
    (hu : (u : k⸨X⸩) = algebraMap k⟦X⟧ k⸨X⸩ (1 + PowerSeries.X ^ m * g)) :
    u ∈ modelPrincipalUnits k m := by
  obtain ⟨w, hw⟩ := show IsUnit (1 + PowerSeries.X ^ m * g : k⟦X⟧) from by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hz : PowerSeries.constantCoeff (PowerSeries.X ^ m * g : k⟦X⟧) = 0 := by
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_mul]
    rw [map_add, map_one, hz, add_zero]
    exact isUnit_one
  refine ⟨w, ?_, ?_⟩
  · change ((w : k⟦X⟧) - 1) ∈ Ideal.span {PowerSeries.X ^ m}
    rw [hw]
    rw [show (1 + PowerSeries.X ^ m * g : k⟦X⟧) - 1 = PowerSeries.X ^ m * g by ring]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · apply Units.ext
    show (algebraMap k⟦X⟧ k⸨X⸩) (w : k⟦X⟧) = (u : k⸨X⸩)
    rw [hw, hu]

/-- A model principal unit, as a Laurent unit, has the `1 + X^m * g`
form. -/
theorem exists_eq_one_add_X_pow_mul_of_mem_modelPrincipalUnits {m : ℕ}
    {u : (k⸨X⸩)ˣ} (hu : u ∈ modelPrincipalUnits k m) :
    ∃ g : k⟦X⟧,
      (u : k⸨X⸩) = algebraMap k⟦X⟧ k⸨X⸩ (1 + PowerSeries.X ^ m * g) := by
  obtain ⟨w, hw, rfl⟩ := hu
  change ((w : k⟦X⟧) - 1) ∈ Ideal.span {PowerSeries.X ^ m} at hw
  rw [Ideal.mem_span_singleton] at hw
  obtain ⟨g, hg⟩ := hw
  refine ⟨g, ?_⟩
  show (algebraMap k⟦X⟧ k⸨X⸩) (w : k⟦X⟧) =
    (algebraMap k⟦X⟧ k⸨X⸩) (1 + PowerSeries.X ^ m * g)
  congr 1
  linear_combination hg

/-- The coefficient condition for higher-unit norm membership follows from
principal-unit membership. -/
private theorem coeff_inv_one_of_mem_powerSeriesPrincipalUnits (u : k⟦X⟧ˣ)
    (m : ℕ) (hu : u ∈ powerSeriesPrincipalUnits k m)
    (j : ℕ) (hj : j < m) :
    PowerSeries.coeff j ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
      PowerSeries.coeff j (1 : k⟦X⟧) := by
  have h1 : (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) - 1) =
      -(((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * ((u : k⟦X⟧) - 1)) := by
    have hmul : ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * (u : k⟦X⟧) = 1 := by
      exact_mod_cast Units.inv_mul u
    linear_combination hmul
  have hu' : ((u : k⟦X⟧) - 1) ∈ Ideal.span {PowerSeries.X ^ m} := hu
  have hdvd : (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) - 1) ∈ Ideal.span {PowerSeries.X ^ m} := by
    rw [h1]
    rw [show -(((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * ((u : k⟦X⟧) - 1)) =
        (-((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) * ((u : k⟦X⟧) - 1) from by ring]
    exact Ideal.mul_mem_left _ _ hu'
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hdvd
  have h2 := hdvd j hj
  rw [map_sub] at h2
  exact eq_of_sub_eq_zero h2

/-- The sharp standard subgroup consists of norms from the standard level
field over the Laurent model: the inclusion
`⟨X⟩ × U^(n+1) ⊆ N(level_n)`. -/
theorem modelStandardSubgroup_le_modelNormSubgroup (n : ℕ) :
    Subgroup.zpowers (modelUniformizer k) ⊔ modelPrincipalUnits k (n + 1) ≤
      modelNormSubgroup k n := by
  apply sup_le
  · rw [Subgroup.zpowers_le]
    exact modelUniformizer_mem_modelNormSubgroup k n
  · rintro x ⟨u, hu, rfl⟩
    exact higherUnit_mem_modelNormSubgroup k u n (fun j hj =>
      coeff_inv_one_of_mem_powerSeriesPrincipalUnits k u (n + 1) hu j hj)

end ModelAssembly

end NT0349ModelSide

end
end NT0349Inline_NT0349CompletedThetaPrimitive


/-! ===== inlined from `NT0349Transport.lean` ===== -/

section NT0349Inline_NT0349Transport

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! # NT0349: transport of the model Lubin–Tate factor to the abstract field

The model norm containment over `𝓀[K]⸨X⸩` is transported along the Cohen
equivalence `cohenFieldEquiv : 𝓀[K]⸨X⸩ ≃+* K` to the abstract
equal-characteristic local field `K`. -/

namespace NT0349Transport

open NT0349Teichmuller NT0349ModelSide
open scoped ValuativeRel LaurentSeries PowerSeries

noncomputable section

/-- An irreducible valuation integer whose field image is the inverse of the
prescribed positive uniformizer. -/
theorem exists_irreducible_integer_coe_eq_inv
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ϖ : Kˣ}
    (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1) :
    ∃ π : 𝒪[K], Irreducible π ∧ ((π : 𝒪[K]) : K) = ((ϖ⁻¹ : Kˣ) : K) := by
  let π₀ := LocalFieldTheory.chosenIntegerRingUniformizer K
  have hπ₀ : Irreducible π₀ :=
    LocalFieldTheory.chosenIntegerRingUniformizer_irreducible K
  let π₀f : Kˣ := LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerFieldUnit K π₀ hπ₀
  have hπ₀v : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul π₀f) = -1 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply]
    exact LocalFieldTheory.v_integerRingIrreducibleFieldUnit K π₀ hπ₀ π₀f rfl
  have hx : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul (ϖ⁻¹ / π₀f)) = 0 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_div,
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_inv,
      hϖ, hπ₀v]
    ring
  let u := LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitOfValuationMapZero K
    (ϖ⁻¹ / π₀f) hx
  refine ⟨(u : 𝒪[K]) * π₀, ?_, ?_⟩
  · have hassoc : Associated ((u : 𝒪[K]) * π₀) π₀ := by
      refine ⟨u⁻¹, ?_⟩
      show ((u : 𝒪[K]) * π₀) * ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = π₀
      rw [mul_comm (u : 𝒪[K]) π₀, mul_assoc, Units.mul_inv, mul_one]
    exact hassoc.symm.irreducible hπ₀
  · show ((((u : 𝒪[K]ˣ) : 𝒪[K]) * π₀ : 𝒪[K]) : K) = ((ϖ⁻¹ : Kˣ) : K)
    rw [Subring.coe_mul]
    have hu := LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitOfValuationMapZero_spec K
      (ϖ⁻¹ / π₀f) hx
    have hu' : (((u : 𝒪[K]ˣ) : 𝒪[K]) : K) = ((ϖ⁻¹ / π₀f : Kˣ) : K) := by
      have h2 : ((LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u : Kˣ) : K) =
          ((ϖ⁻¹ / π₀f : Kˣ) : K) := congrArg (fun x : Kˣ => (x : K)) hu
      rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_apply] at h2
      exact h2.symm
    rw [hu']
    have hπ₀K : ((π₀f : Kˣ) : K) ≠ 0 := by
      rw [LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerFieldUnit_coe]
      exact fun h => hπ₀.ne_zero (Subtype.ext h)
    rw [Units.val_div_eq_div_val]
    exact div_mul_cancel₀ _ hπ₀K

section Transport

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (ϖ : Kˣ)
  (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
    (Additive.ofMul ϖ) = 1)

/-- The irreducible integer uniformizer whose field image is `ϖ⁻¹`. -/
noncomputable def transportIntegerUniformizer : 𝒪[K] :=
  Classical.choose (exists_irreducible_integer_coe_eq_inv p K hϖ)

theorem transportIntegerUniformizer_irreducible :
    Irreducible (transportIntegerUniformizer p K ϖ hϖ) :=
  (Classical.choose_spec (exists_irreducible_integer_coe_eq_inv p K hϖ)).1

theorem transportIntegerUniformizer_coe :
    ((transportIntegerUniformizer p K ϖ hϖ : 𝒪[K]) : K) = ((ϖ⁻¹ : Kˣ) : K) :=
  (Classical.choose_spec (exists_irreducible_integer_coe_eq_inv p K hϖ)).2

/-- The Cohen equivalence attached to the prescribed positive
uniformizer. -/
noncomputable def transportEquiv : 𝓀[K]⸨X⸩ ≃+* K :=
  cohenFieldEquiv p K (transportIntegerUniformizer_irreducible p K ϖ hϖ)

/-- The Cohen equivalence sends the Laurent uniformizer `X` to `ϖ⁻¹`. -/
theorem transportEquiv_X :
    transportEquiv p K ϖ hϖ (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩ PowerSeries.X) =
      ((ϖ⁻¹ : Kˣ) : K) := by
  rw [transportEquiv, cohenFieldEquiv_X, transportIntegerUniformizer_coe]

/-- The model field at level `n`. -/
abbrev modelFieldOf (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :=
  ↥(modelLevelField 𝓀[K] n)

/-- The model's base field. -/
abbrev modelBaseOf (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] := 𝓀[K]⸨X⸩

/-- The `K`-algebra structure on the model field, transported along the
Cohen equivalence. -/
@[reducible] noncomputable def transportedAlgebra (n : ℕ) :
    Algebra K (modelFieldOf K n) :=
  RingHom.toAlgebra ((algebraMap (modelBaseOf K) (modelFieldOf K n)).comp
    (transportEquiv p K ϖ hϖ).symm.toRingHom)

theorem transportedAlgebra_comp (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    (algebraMap K (modelFieldOf K n)).comp (transportEquiv p K ϖ hϖ).toRingHom =
      (RingEquiv.refl _).toRingHom.comp
        (algebraMap (modelBaseOf K) (modelFieldOf K n)) := by
  letI := transportedAlgebra p K ϖ hϖ n
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply]
  show (algebraMap (modelBaseOf K) (modelFieldOf K n))
      ((transportEquiv p K ϖ hϖ).symm (transportEquiv p K ϖ hϖ x)) =
      algebraMap (modelBaseOf K) (modelFieldOf K n) x
  rw [RingEquiv.symm_apply_apply]

/-- The transported algebra map, evaluated. -/
theorem transportedAlgebra_apply (n : ℕ) (x : modelBaseOf K) :
    letI := transportedAlgebra p K ϖ hϖ n
    algebraMap K (modelFieldOf K n) (transportEquiv p K ϖ hϖ x) =
      algebraMap (modelBaseOf K) (modelFieldOf K n) x := by
  letI := transportedAlgebra p K ϖ hϖ n
  have h := DFunLike.congr_fun (transportedAlgebra_comp p K ϖ hϖ n) x
  simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.refl_apply] using h

/-- The model field is finite-dimensional over `K`. -/
theorem transported_finiteDimensional (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    FiniteDimensional K (modelFieldOf K n) := by
  letI := transportedAlgebra p K ϖ hϖ n
  haveI : Module.Finite (modelBaseOf K) (modelFieldOf K n) :=
    modelLevelField_finiteDimensional 𝓀[K] n
  exact Module.Finite.of_equiv_equiv (transportEquiv p K ϖ hϖ) (RingEquiv.refl _)
    (transportedAlgebra_comp p K ϖ hϖ n)

/-- The finrank of the model field over `K` equals the model finrank. -/
theorem transported_finrank (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    Module.finrank K (modelFieldOf K n) = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  letI := transportedAlgebra p K ϖ hϖ n
  have hfinrankB : Module.finrank (modelBaseOf K) (modelFieldOf K n) =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n :=
    modelLevelField_finrank 𝓀[K] n
  rw [← hfinrankB]
  apply Algebra.finrank_eq_of_equiv_equiv (transportEquiv p K ϖ hϖ).symm
    (RingEquiv.refl _)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply]
  show (algebraMap (modelBaseOf K) (modelFieldOf K n))
      ((transportEquiv p K ϖ hϖ).symm x) = algebraMap K (modelFieldOf K n) x
  rw [← transportedAlgebra_apply p K ϖ hϖ n ((transportEquiv p K ϖ hϖ).symm x)]
  exact congrArg _ (RingEquiv.apply_symm_apply (transportEquiv p K ϖ hϖ) x)

/-- The Galois group of the transported extension is canonically equivalent
to the model one. -/
noncomputable def galEquivModel (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    Gal(modelFieldOf K n / K) ≃* Gal(modelFieldOf K n / modelBaseOf K) := by
  letI := transportedAlgebra p K ϖ hϖ n
  exact MulEquiv.mk
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := fun x => by
            rw [← transportedAlgebra_apply p K ϖ hϖ n x]
            exact σ.commutes _ }
      invFun := fun τ =>
        { τ.toRingEquiv with
          commutes' := fun c => by
            have h1 := transportedAlgebra_apply p K ϖ hϖ n
              ((transportEquiv p K ϖ hϖ).symm c)
            rw [RingEquiv.apply_symm_apply] at h1
            rw [h1]
            exact τ.commutes _ }
      left_inv := fun σ => by
        apply AlgEquiv.ext
        intro x
        rfl
      right_inv := fun τ => by
        apply AlgEquiv.ext
        intro x
        rfl }
    (fun σ τ => by
      apply AlgEquiv.ext
      intro x
      rfl)

/-- The model field is Galois over `K`. -/
theorem transported_isGalois (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    IsGalois K (modelFieldOf K n) := by
  letI := transportedAlgebra p K ϖ hϖ n
  haveI := transported_finiteDimensional p K ϖ hϖ n
  apply IsGalois.of_card_aut_eq_finrank
  haveI : IsGalois (modelBaseOf K) (modelFieldOf K n) :=
    modelLevelField_isGalois 𝓀[K] n
  have hfinrankB : Module.finrank (modelBaseOf K) (modelFieldOf K n) =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n :=
    modelLevelField_finrank 𝓀[K] n
  have hgal : Nat.card Gal(modelFieldOf K n / K) =
      Nat.card Gal(modelFieldOf K n / modelBaseOf K) :=
    Nat.card_congr (galEquivModel p K ϖ hϖ n).toEquiv
  have hcard := IsGalois.card_aut_eq_finrank (modelBaseOf K) (modelFieldOf K n)
  rw [hgal, hcard, hfinrankB]
  exact (transported_finrank p K ϖ hϖ n).symm

/-- The model field is an abelian Galois extension of `K`. -/
theorem transported_isAbelianGalois (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    IsAbelianGalois K (modelFieldOf K n) := by
  letI := transportedAlgebra p K ϖ hϖ n
  haveI := transported_isGalois p K ϖ hϖ n
  haveI : IsMulCommutative Gal(modelFieldOf K n / modelBaseOf K) :=
    (modelLevelField_isAbelianGalois 𝓀[K] n).toIsMulCommutative
  have hcomm : ∀ σ τ : Gal(modelFieldOf K n / K), σ * τ = τ * σ := by
    intro σ τ
    apply (galEquivModel p K ϖ hϖ n).injective
    show galEquivModel p K ϖ hϖ n (σ * τ) = galEquivModel p K ϖ hϖ n (τ * σ)
    rw [map_mul, map_mul]
    exact mul_comm _ _
  haveI : IsMulCommutative Gal(modelFieldOf K n / K) := ⟨⟨hcomm⟩⟩
  exact ⟨⟩



variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (ϖ : Kˣ)
  (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
    (Additive.ofMul ϖ) = 1)

/-- Irreducibility transports along a ring equivalence of fields. -/
private theorem irreducible_map_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) {P : Polynomial R} (hP : Irreducible P) :
    Irreducible (P.map e.toRingHom) := by
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
    apply RingHom.ext
    intro x
    show e.symm (e x) = x
    exact RingEquiv.symm_apply_apply e x
  have hround : ∀ Q : Polynomial R, (Q.map e.toRingHom).map e.symm.toRingHom = Q := by
    intro Q
    rw [Polynomial.map_map, hid, Polynomial.map_id]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hP.1 ((Polynomial.isUnit_map e.toRingHom).mp hu)
  · intro Q₁ Q₂ hmul
    have hmul' : P = (Q₁.map e.symm.toRingHom) * (Q₂.map e.symm.toRingHom) := by
      have h0 := congrArg (Polynomial.map e.symm.toRingHom) hmul
      rw [Polynomial.map_mul, hround] at h0
      exact h0
    rcases hP.2 hmul' with h | h
    · exact Or.inl ((Polynomial.isUnit_map e.symm.toRingHom).mp h)
    · exact Or.inr ((Polynomial.isUnit_map e.symm.toRingHom).mp h)

/-- The transported primitive polynomial over `K`. -/
noncomputable def transportedPrim (n : ℕ) : Polynomial K :=
  (NT0349ModelSide.changedLaurentPrim 𝓀[K] 1 n).map (transportEquiv p K ϖ hϖ).toRingHom

theorem transportedPrim_monic (n : ℕ) : (transportedPrim p K ϖ hϖ n).Monic :=
  (NT0349ModelSide.changedLaurentPrim_monic 𝓀[K] 1 n).map _

theorem transportedPrim_natDegree (n : ℕ) :
    (transportedPrim p K ϖ hϖ n).natDegree =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  rw [transportedPrim,
    (NT0349ModelSide.changedLaurentPrim_monic 𝓀[K] 1 n).natDegree_map,
    NT0349ModelSide.changedLaurentPrim_natDegree]

theorem transportedPrim_irreducible (n : ℕ) :
    Irreducible (transportedPrim p K ϖ hϖ n) :=
  irreducible_map_of_ringEquiv (transportEquiv p K ϖ hϖ)
    (NT0349ModelSide.changedLaurentPrim_irreducible 𝓀[K] 1 n)

theorem transportedPrim_separable (n : ℕ) :
    (transportedPrim p K ϖ hϖ n).Separable :=
  Polynomial.Separable.map (NT0349ModelSide.changedLaurentPrim_separable 𝓀[K] 1 n)

/-- The transported polynomial, viewed over the separable closure. -/
noncomputable def transportedPrimSep (n : ℕ) : Polynomial (SeparableClosure K) :=
  (transportedPrim p K ϖ hϖ n).map (algebraMap K (SeparableClosure K))

theorem transportedPrimSep_separable (n : ℕ) :
    (transportedPrimSep p K ϖ hϖ n).Separable :=
  Polynomial.Separable.map (transportedPrim_separable p K ϖ hϖ n)

theorem transportedPrimSep_natDegree (n : ℕ) :
    (transportedPrimSep p K ϖ hϖ n).natDegree =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  rw [show transportedPrimSep p K ϖ hϖ n = (transportedPrim p K ϖ hϖ n).map
      (algebraMap K (SeparableClosure K)) from rfl]
  rw [(transportedPrim_monic p K ϖ hϖ n).natDegree_map, transportedPrim_natDegree]

/-- The transported polynomial over the separable closure has positive
degree. -/
theorem transportedPrimSep_degree_ne_zero (n : ℕ) :
    (transportedPrimSep p K ϖ hϖ n).degree ≠ 0 := by
  have hmonic : (transportedPrimSep p K ϖ hϖ n).Monic :=
    (transportedPrim_monic p K ϖ hϖ n).map _
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, transportedPrimSep_natDegree]
  exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt
    (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (pow_pos Nat.card_pos n)).ne'

/-- A root of the transported polynomial in the separable closure. -/
noncomputable def transportedRoot (n : ℕ) : SeparableClosure K :=
  Classical.choose (IsSepClosed.exists_root (transportedPrimSep p K ϖ hϖ n)
    (transportedPrimSep_degree_ne_zero p K ϖ hϖ n)
    (transportedPrimSep_separable p K ϖ hϖ n))

theorem transportedRoot_isRoot (n : ℕ) :
    (transportedPrimSep p K ϖ hϖ n).IsRoot (transportedRoot p K ϖ hϖ n) :=
  Classical.choose_spec (IsSepClosed.exists_root _
    (transportedPrimSep_degree_ne_zero p K ϖ hϖ n)
    (transportedPrimSep_separable p K ϖ hϖ n))

/-- The root evaluates the transported polynomial to zero (over `K`). -/
theorem aeval_transportedRoot (n : ℕ) :
    Polynomial.aeval (transportedRoot p K ϖ hϖ n) (transportedPrim p K ϖ hϖ n) = 0 := by
  have h := transportedRoot_isRoot p K ϖ hϖ n
  rw [Polynomial.IsRoot] at h
  rw [show transportedPrimSep p K ϖ hϖ n = (transportedPrim p K ϖ hϖ n).map
      (algebraMap K (SeparableClosure K)) from rfl, Polynomial.eval_map] at h
  rw [Polynomial.aeval_def]
  exact h

/-- The generator of the model field, as an element of the model field. -/
private noncomputable def modelGen (n : ℕ) : modelFieldOf K n :=
  ⟨NT0349CompletedActualGeneration.root 𝓀[K] n,
    IntermediateField.mem_adjoin_simple_self _ _⟩

/-- The generator evaluates the transported polynomial to zero in the
transported algebra. -/
private theorem aeval_modelGen_transportedPrim (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    Polynomial.aeval (modelGen K n) (transportedPrim p K ϖ hϖ n) = 0 := by
  letI := transportedAlgebra p K ϖ hϖ n
  have hroot : Polynomial.aeval (NT0349CompletedActualGeneration.root 𝓀[K] n)
      (NT0349ModelSide.changedLaurentPrim 𝓀[K] 1 n) = 0 := by
    have h := NT0349ModelSide.root_isRoot_changedLaurentPrim_one 𝓀[K] n
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h
    rw [Polynomial.aeval_def]
    exact h
  rw [transportedPrim, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K (modelFieldOf K n)).comp
      (transportEquiv p K ϖ hϖ).toRingHom =
      algebraMap (modelBaseOf K) (modelFieldOf K n) := by
    apply RingHom.ext
    intro x
    exact transportedAlgebra_apply p K ϖ hϖ n x
  rw [hcomp, ← Polynomial.aeval_def]
  apply RingHom.injective (modelLevelField 𝓀[K] n).val.toRingHom
  rw [map_zero]
  show (modelLevelField 𝓀[K] n).val (Polynomial.aeval (modelGen K n)
      (NT0349ModelSide.changedLaurentPrim 𝓀[K] 1 n)) = 0
  rw [← Polynomial.aeval_algHom_apply (modelLevelField 𝓀[K] n).val]
  rw [show (modelLevelField 𝓀[K] n).val (modelGen K n) =
      NT0349CompletedActualGeneration.root 𝓀[K] n from rfl]
  exact hroot

/-- The transported polynomial is the minimal polynomial of the model
generator over `K`. -/
theorem transportedPrim_minpoly_gen (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    minpoly K (modelGen K n) = transportedPrim p K ϖ hϖ n := by
  letI := transportedAlgebra p K ϖ hϖ n
  have hroot := aeval_modelGen_transportedPrim p K ϖ hϖ n
  have hmin := minpoly.eq_of_irreducible (transportedPrim_irreducible p K ϖ hϖ n) hroot
  rw [(transportedPrim_monic p K ϖ hϖ n).leadingCoeff, inv_one, Polynomial.C_1,
    mul_one] at hmin
  exact hmin.symm

/-- The model generator is integral over `K`. -/
private theorem modelGen_isIntegral (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    IsIntegral K (modelGen K n) := by
  letI := transportedAlgebra p K ϖ hϖ n
  exact ⟨transportedPrim p K ϖ hϖ n, transportedPrim_monic p K ϖ hϖ n,
    aeval_modelGen_transportedPrim p K ϖ hϖ n⟩

/-- The model field is generated over `K` by the model generator. -/
private theorem adjoin_modelGen_eq_top (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    IntermediateField.adjoin K ({modelGen K n} : Set (modelFieldOf K n)) = ⊤ := by
  letI := transportedAlgebra p K ϖ hϖ n
  haveI := transported_finiteDimensional p K ϖ hϖ n
  apply (Field.primitive_element_iff_minpoly_natDegree_eq K (modelGen K n)).2
  rw [transportedPrim_minpoly_gen, transportedPrim_natDegree]
  exact (transported_finrank p K ϖ hϖ n).symm

/-- The model field is `K`-equivalent to the AdjoinRoot of the transported
polynomial. -/
noncomputable def modelFieldAlgEquivAdjoinRootK (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    modelFieldOf K n ≃ₐ[K] AdjoinRoot (transportedPrim p K ϖ hϖ n) := by
  letI := transportedAlgebra p K ϖ hϖ n
  haveI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  have hint : IsIntegral K (modelGen K n) := modelGen_isIntegral p K ϖ hϖ n
  have htop : IntermediateField.adjoin K ({modelGen K n} : Set (modelFieldOf K n)) = ⊤ :=
    adjoin_modelGen_eq_top p K ϖ hϖ n
  have e0 : AdjoinRoot (minpoly K (modelGen K n)) ≃ₐ[K]
      ↥(IntermediateField.adjoin K ({modelGen K n} : Set (modelFieldOf K n))) :=
    IntermediateField.adjoinRootEquivAdjoin K hint
  have e1 : ↥(IntermediateField.adjoin K ({modelGen K n} : Set (modelFieldOf K n))) ≃ₐ[K]
      modelFieldOf K n :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  rw [transportedPrim_minpoly_gen p K ϖ hϖ n] at e0
  exact (e0.trans e1).symm

/-- The AdjoinRoot model is Galois over `K`. -/
theorem adjoinRoot_isGalois (n : ℕ) :
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    IsGalois K (AdjoinRoot (transportedPrim p K ϖ hϖ n)) := by
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  letI := transportedAlgebra p K ϖ hϖ n
  haveI := transported_isGalois p K ϖ hϖ n
  exact (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n).transfer_galois.mp
    (transported_isGalois p K ϖ hϖ n)

/-- The AdjoinRoot model is an abelian Galois extension of `K`. -/
theorem adjoinRoot_isAbelianGalois (n : ℕ) :
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    IsAbelianGalois K (AdjoinRoot (transportedPrim p K ϖ hϖ n)) := by
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  haveI := transported_isAbelianGalois p K ϖ hϖ n
  haveI := adjoinRoot_isGalois p K ϖ hϖ n
  letI := transportedAlgebra p K ϖ hϖ n
  haveI : IsMulCommutative Gal(modelFieldOf K n/K) :=
    (transported_isAbelianGalois p K ϖ hϖ n).toIsMulCommutative
  haveI : IsMulCommutative Gal(AdjoinRoot (transportedPrim p K ϖ hϖ n)/K) := by
    have e := AlgEquiv.autCongr (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n)
    exact ⟨⟨fun σ τ => e.symm.injective (by
      rw [map_mul, map_mul]
      exact mul_comm _ _)⟩⟩
  exact ⟨⟩

/-- The AdjoinRoot model embeds into the separable closure over `K`. -/
noncomputable def adjoinRootToSepClosure (n : ℕ) :
    AdjoinRoot (transportedPrim p K ϖ hϖ n) →ₐ[K] SeparableClosure K := by
  haveI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  exact AdjoinRoot.liftAlgHom _ (Algebra.ofId K (SeparableClosure K))
    (transportedRoot p K ϖ hϖ n) (by
      have h := aeval_transportedRoot p K ϖ hϖ n
      rw [Polynomial.aeval_def] at h
      convert h using 1)

/-- The target intermediate field of the separable closure: the field
generated by the chosen root of the transported polynomial. -/
noncomputable def transportTarget (n : ℕ) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K {transportedRoot p K ϖ hϖ n}

/-- The AdjoinRoot model is `K`-equivalent to the target field. -/
noncomputable def adjoinRootAlgEquivTarget (n : ℕ) :
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    AdjoinRoot (transportedPrim p K ϖ hϖ n) ≃ₐ[K] ↥(transportTarget p K ϖ hϖ n) := by
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  have hint : IsIntegral K (transportedRoot p K ϖ hϖ n) :=
    ⟨transportedPrim p K ϖ hϖ n, transportedPrim_monic p K ϖ hϖ n,
      aeval_transportedRoot p K ϖ hϖ n⟩
  have h := IntermediateField.adjoinRootEquivAdjoin K hint
  rw [show minpoly K (transportedRoot p K ϖ hϖ n) = transportedPrim p K ϖ hϖ n from by
    have hmin := minpoly.eq_of_irreducible (transportedPrim_irreducible p K ϖ hϖ n)
      (aeval_transportedRoot p K ϖ hϖ n)
    rw [(transportedPrim_monic p K ϖ hϖ n).leadingCoeff, inv_one, Polynomial.C_1,
      mul_one] at hmin
    exact hmin.symm] at h
  exact h



variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (ϖ : Kˣ)
  (hϖ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
    (Additive.ofMul ϖ) = 1)
/-- Norm-subgroup ranges are preserved by algebra equivalences. -/
private theorem normSubgroup_range_congr_of_algEquiv {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) :
    (LocalFieldTheory.normUnits K L₁).range = (LocalFieldTheory.normUnits K L₂).range := by
  have key : (LocalFieldTheory.normUnits K L₂).comp
      (Units.mapEquiv e.toRingEquiv.toMulEquiv).toMonoidHom =
      LocalFieldTheory.normUnits K L₁ := by
    apply MonoidHom.ext
    intro y
    apply Units.ext
    show Algebra.norm K ((Units.mapEquiv e.toRingEquiv.toMulEquiv y : L₂ˣ) : L₂) =
      Algebra.norm K (y : L₁)
    rw [NT0349Teichmuller.unitsMapEquiv_coe]
    exact Algebra.norm_eq_of_algEquiv e _
  ext x
  rw [← key]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Units.mapEquiv e.toRingEquiv.toMulEquiv y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(Units.mapEquiv e.toRingEquiv.toMulEquiv).symm y, ?_⟩
    rw [MonoidHom.comp_apply]
    congr 1
    exact MulEquiv.apply_symm_apply _ _

/-- The `K`-equivalence is `σ`-semilinear on the base. -/
private theorem modelFieldAlgEquivAdjoinRootK_algebraMap (n : ℕ)
    (b : modelBaseOf K) :
    letI := transportedAlgebra p K ϖ hϖ n
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n)
      (algebraMap (modelBaseOf K) (modelFieldOf K n) b) =
      algebraMap K (AdjoinRoot (transportedPrim p K ϖ hϖ n))
        ((transportEquiv p K ϖ hϖ) b) := by
  letI := transportedAlgebra p K ϖ hϖ n
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  rw [← transportedAlgebra_apply p K ϖ hϖ n b]
  exact AlgEquiv.commutes _ _

/-- The norm of the AdjoinRoot model over `K` is the Cohen image of the
model norm. -/
private theorem norm_adjoinRoot_eq_cohen (n : ℕ) (x : modelFieldOf K n) :
    letI := transportedAlgebra p K ϖ hϖ n
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    Algebra.norm K ((modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n) x) =
      (transportEquiv p K ϖ hϖ) (Algebra.norm (modelBaseOf K) x) := by
  letI := transportedAlgebra p K ϖ hϖ n
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  have key := Algebra.norm_eq_of_equiv_equiv (transportEquiv p K ϖ hϖ)
    (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n).toRingEquiv ?_ x
  · -- key : Algebra.norm B x = σ.symm (norm K (τ x))
    rw [key, RingEquiv.apply_symm_apply, AlgEquiv.coe_ringEquiv']
  · apply RingHom.ext
    intro b
    show algebraMap K (AdjoinRoot (transportedPrim p K ϖ hϖ n))
        ((transportEquiv p K ϖ hϖ) b) =
      (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n)
        (algebraMap (modelBaseOf K) (modelFieldOf K n) b)
    exact (modelFieldAlgEquivAdjoinRootK_algebraMap p K ϖ hϖ n b).symm

/-- The norm subgroup of the AdjoinRoot model is the Cohen image of the
model norm subgroup. -/
theorem normSubgroup_adjoinRoot_eq_map (n : ℕ) :
    letI := transportedAlgebra p K ϖ hϖ n
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    (LocalFieldTheory.normUnits K (AdjoinRoot (transportedPrim p K ϖ hϖ n))).range =
      (NT0349ModelSide.modelNormSubgroup 𝓀[K] n).map
        (Units.mapEquiv (transportEquiv p K ϖ hϖ).toMulEquiv).toMonoidHom := by
  letI := transportedAlgebra p K ϖ hϖ n
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := (Units.mapEquiv
      (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n).toRingEquiv.toMulEquiv).surjective y
    subst hz
    refine ⟨LocalFieldTheory.normUnits (modelBaseOf K) (modelFieldOf K n) z, ⟨z, rfl⟩, ?_⟩
    apply Units.ext
    simp only [LocalFieldTheory.normUnits_apply_coe, NT0349Teichmuller.unitsMapEquiv_coe]
    exact (norm_adjoinRoot_eq_cohen p K ϖ hϖ n ↑z).symm
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨Units.mapEquiv
        (modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n).toRingEquiv.toMulEquiv z, ?_⟩
    apply Units.ext
    simp only [LocalFieldTheory.normUnits_apply_coe, NT0349Teichmuller.unitsMapEquiv_coe]
    exact norm_adjoinRoot_eq_cohen p K ϖ hϖ n ↑z


/-- The Cohen image of the model principal units is the principal-unit
filtration of `K`. -/
theorem modelPrincipalUnits_map_cohen (n : ℕ) :
    (NT0349ModelSide.modelPrincipalUnits 𝓀[K] (n + 1)).map
      (Units.mapEquiv (transportEquiv p K ϖ hϖ).toMulEquiv).toMonoidHom =
      NT0349PowerSeparation.fieldPrincipalUnits K (n + 1) := by
  apply le_antisymm
  · rintro x ⟨u, hu, rfl⟩
    obtain ⟨g, hg⟩ :=
      NT0349ModelSide.exists_eq_one_add_X_pow_mul_of_mem_modelPrincipalUnits 𝓀[K] hu
    exact NT0349Teichmuller.cohenFieldEquiv_mem_principalUnits p K
      (transportIntegerUniformizer_irreducible p K ϖ hϖ) (n + 1)
      (Nat.zero_lt_succ n) g u hg
  · intro x hx
    obtain ⟨u, ⟨g, hu⟩, rfl⟩ :=
      NT0349Teichmuller.mem_principalUnits_image_cohenFieldEquiv p K
        (transportIntegerUniformizer_irreducible p K ϖ hϖ) (n + 1)
        (Nat.zero_lt_succ n) x hx
    exact ⟨u, NT0349ModelSide.one_add_X_pow_mul_mem_modelPrincipalUnits 𝓀[K]
      (n + 1) (Nat.zero_lt_succ n) g u hu, rfl⟩

/-- The Cohen image of the model standard subgroup is the standard subgroup
of `K` at the same level. -/
theorem standardSubgroup_map_cohen (n : ℕ) :
    (Subgroup.zpowers (NT0349ModelSide.modelUniformizer 𝓀[K]) ⊔
      NT0349ModelSide.modelPrincipalUnits 𝓀[K] (n + 1)).map
        (Units.mapEquiv (transportEquiv p K ϖ hϖ).toMulEquiv).toMonoidHom =
      NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 (n + 1) := by
  rw [Subgroup.map_sup, MonoidHom.map_zpowers]
  rw [NT0349PowerSeparation.uniformizerPrincipalSubgroup]
  congr 1
  · rw [pow_one]
    rw [show ((Units.mapEquiv (transportEquiv p K ϖ hϖ).toMulEquiv).toMonoidHom)
        (NT0349ModelSide.modelUniformizer 𝓀[K]) = ϖ⁻¹ from by
      apply Units.ext
      show (transportEquiv p K ϖ hϖ)
          (((NT0349ModelSide.modelUniformizer 𝓀[K]) : (𝓀[K]⸨X⸩)ˣ) : 𝓀[K]⸨X⸩) =
          ((ϖ⁻¹ : Kˣ) : K)
      rw [show (((NT0349ModelSide.modelUniformizer 𝓀[K]) : (𝓀[K]⸨X⸩)ˣ) : 𝓀[K]⸨X⸩) =
          (algebraMap 𝓀[K]⟦X⟧ 𝓀[K]⸨X⸩) PowerSeries.X from rfl]
      exact transportEquiv_X p K ϖ hϖ]
    exact Subgroup.zpowers_inv
  · exact modelPrincipalUnits_map_cohen p K ϖ hϖ n

/-- The norm subgroup of the target field contains the sharp standard
subgroup. -/
theorem standardSubgroup_le_normSubgroup_target (n : ℕ) :
    letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
      ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
    letI : FiniteDimensional K ↥(transportTarget p K ϖ hϖ n) :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨transportedPrim p K ϖ hϖ n, transportedPrim_monic p K ϖ hϖ n,
          aeval_transportedRoot p K ϖ hϖ n⟩)
    NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 (n + 1) ≤
      ClassFieldTheory.fieldNormSubgroup K ↥(transportTarget p K ϖ hϖ n) := by
  letI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  letI : FiniteDimensional K ↥(transportTarget p K ϖ hϖ n) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨transportedPrim p K ϖ hϖ n, transportedPrim_monic p K ϖ hϖ n,
        aeval_transportedRoot p K ϖ hϖ n⟩)
  letI := transportedAlgebra p K ϖ hϖ n
  have hmodel := NT0349ModelSide.modelStandardSubgroup_le_modelNormSubgroup 𝓀[K] n
  have hmap := Subgroup.map_mono
    (f := (Units.mapEquiv (transportEquiv p K ϖ hϖ).toMulEquiv).toMonoidHom) hmodel
  rw [standardSubgroup_map_cohen, ← normSubgroup_adjoinRoot_eq_map] at hmap
  -- hmap : uniformizerPrincipalSubgroup K ϖ 1 (n+1) ≤ N(AdjoinRoot/K)
  -- N(AdjoinRoot/K) = N(↥T/K) = fieldNormSubgroup K ↥T
  have hnormeq : (LocalFieldTheory.normUnits K (AdjoinRoot (transportedPrim p K ϖ hϖ n))).range =
      ClassFieldTheory.fieldNormSubgroup K ↥(transportTarget p K ϖ hϖ n) := by
    rw [show ClassFieldTheory.fieldNormSubgroup K ↥(transportTarget p K ϖ hϖ n) =
        (LocalFieldTheory.normUnits K ↥(transportTarget p K ϖ hϖ n)).range from rfl]
    apply normSubgroup_range_congr_of_algEquiv
    exact adjoinRootAlgEquivTarget p K ϖ hϖ n
  rw [hnormeq] at hmap
  exact hmap


end Transport
end
end NT0349Transport


end NT0349Inline_NT0349Transport


/-! ===== inlined from `NT0349RamifiedFactor.lean` ===== -/

section NT0349Inline_NT0349RamifiedFactor

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! # NT0349: the ramified (Lubin–Tate) factor, discharged

Assembles:
1. the unit-quotient cardinality computation
   `[Kˣ : ⟨ϖ⟩ ⊔ U^(m)] = (q - 1) * q^(m - 1)` (residue units at level 1,
   successive principal-unit quotients of size `q`);
2. the transported model containment
   `⟨ϖ⟩ ⊔ U^(n+1) ≤ N(T/K)` (`NT0349Transport.standardSubgroup_le_normSubgroup_target`);
3. the class-formation index theorem
   `[Kˣ : N(T/K)] = [T : K]` (`actual_norm_subgroup_index_eq_finrank`);
4. equality of subgroups from inclusion plus equal finite indices;

to discharge `NT0349Scratch.RamifiedFactorInput K`. -/

namespace NT0349RamifiedFactor

open NT0349Transport
open scoped ValuativeRel

noncomputable section

section UnitQuotientCard

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- The canonical homomorphism from integer units to field units modulo the
standard subgroup `⟨ϖ⟩ ⊔ U^(m)`. -/
noncomputable def integerUnitsToQuotStandard
    (ϖ : Kˣ) (m : ℕ) :
    𝒪[K]ˣ →* Kˣ ⧸ NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m :=
  (QuotientGroup.mk' _).comp (integerUnitsToFieldUnits K)

/-- The quotient map from integer units onto `Kˣ ⧸ (⟨ϖ⟩ ⊔ U^(m))` is
surjective: every field unit decomposes as an integer unit times a power of
`ϖ`. -/
theorem integerUnitsToQuotStandard_surjective
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (m : ℕ) :
    Function.Surjective (integerUnitsToQuotStandard K ϖ m) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨u, hu⟩ := exists_integerUnit_mul_uniformizer_zpow K ϖ hϖ x
  refine ⟨u, ?_⟩
  have hpow : ϖ ^ valuationMap K (Additive.ofMul x) ∈
      NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m := by
    have h1 : ϖ ^ valuationMap K (Additive.ofMul x) ∈ Subgroup.zpowers ϖ :=
      Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩
    have h2 : Subgroup.zpowers ϖ ≤
        NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m := by
      change Subgroup.zpowers ϖ ≤
        Subgroup.zpowers (ϖ ^ 1) ⊔ NT0349PowerSeparation.fieldPrincipalUnits K m
      rw [pow_one]
      exact le_sup_left
    exact h2 h1
  show (QuotientGroup.mk' (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m))
      (integerUnitsToFieldUnits K u) =
    (QuotientGroup.mk' (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m)) x
  change ((integerUnitsToFieldUnits K u : Kˣ) :
      Kˣ ⧸ NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m) =
    (x : Kˣ ⧸ NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m)
  rw [QuotientGroup.eq]
  rw [← hu, inv_mul_cancel_left]
  exact hpow

/-- The kernel of the integer-units quotient map is exactly the level-`m`
principal-unit subgroup. -/
theorem integerUnitsToQuotStandard_ker
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (m : ℕ) :
    (integerUnitsToQuotStandard K ϖ m).ker = LocalFieldTheory.principalUnits K m := by
  ext u
  rw [MonoidHom.mem_ker]
  constructor
  · intro hu
    have hu' := (QuotientGroup.eq_one_iff _).mp hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hu'
    obtain ⟨k, hky⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hky' : ϖ ^ k = y := by
      rwa [pow_one] at hky
    obtain ⟨v, hv, hvz⟩ := hz
    have h0 : valuationMap K (Additive.ofMul (integerUnitsToFieldUnits K u)) = 0 := by
      rw [valuationMap_apply]
      exact v_integerUnitsToFieldUnits K u
    have hz0 : valuationMap K (Additive.ofMul z) = 0 := by
      rw [← hvz, valuationMap_apply]
      exact v_integerUnitsToFieldUnits K v
    have hyk : valuationMap K (Additive.ofMul y) = k := by
      rw [← hky', valuationMap_ofMul_zpow, hϖ, mul_one]
    have hval : valuationMap K (Additive.ofMul (integerUnitsToFieldUnits K u)) = k := by
      rw [← hyz, valuationMap_ofMul_mul, hyk, hz0, add_zero]
    have hk0 : k = 0 := hval ▸ h0
    subst hk0
    have hy1 : y = 1 := by
      rw [← hky', zpow_zero]
    have huv : integerUnitsToFieldUnits K u = integerUnitsToFieldUnits K v := by
      rw [← hyz, hy1, one_mul, hvz]
    have huv' : u = v := integerUnitsToFieldUnits_injective K huv
    rw [huv']
    exact hv
  · intro hu
    have h1 : integerUnitsToFieldUnits K u ∈
        NT0349PowerSeparation.fieldPrincipalUnits K m :=
      Subgroup.mem_map.mpr ⟨u, hu, rfl⟩
    have h2 : NT0349PowerSeparation.fieldPrincipalUnits K m ≤
        NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m :=
      le_sup_right
    exact (QuotientGroup.eq_one_iff _).mpr (h2 h1)

/-- The index of the standard subgroup equals the cardinality of the
integer-unit level quotient. -/
theorem uniformizerPrincipalSubgroup_index_eq_card_integerUnitsMod
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (m : ℕ) :
    (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m).index =
      Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K m) := by
  rw [Subgroup.index_eq_card]
  show Nat.card (Kˣ ⧸ NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m) =
    Nat.card (𝒪[K]ˣ ⧸ LocalFieldTheory.principalUnits K m)
  have hsurj := integerUnitsToQuotStandard_surjective K ϖ hϖ m
  have hker := integerUnitsToQuotStandard_ker K ϖ hϖ m
  have e1 := (QuotientGroup.quotientKerEquivOfSurjective
    (integerUnitsToQuotStandard K ϖ m) hsurj).toEquiv
  have e2 := Subgroup.quotientEquivOfEq hker
  exact (Nat.card_congr (e2.symm.trans e1)).symm

/-- Cardinality of the level-1 integer-unit quotient: the residue-unit
group. -/
theorem card_integerUnitsModPrincipalUnits_one :
    Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K 1) =
      Nat.card 𝓀[K] - 1 := by
  show Nat.card (IntegerUnitsModPrincipalUnits K) = Nat.card 𝓀[K] - 1
  haveI : Finite (ResidueUnits K) := residueUnitsFinite K
  haveI : Finite (IntegerUnitsModPrincipalUnits K) :=
    Finite.of_equiv (ResidueUnits K)
      (integerUnitsModPrincipalUnitsEquivResidueUnits K).toEquiv.symm
  rw [integerUnitsModPrincipalUnits_card_eq_residueUnits_card K]
  rw [show Nat.card (ResidueUnits K) = Nat.card 𝓀[K]ˣ from
    Nat.card_congr (residueUnitsConcreteEquiv K).toEquiv]
  exact Nat.card_units 𝓀[K]

/-- Cardinality step: the level-`n+1` quotient is `q` times the level-`n`
quotient (exactness of the principal-unit tower). -/
theorem card_integerUnitsModPrincipalUnits_succ
    (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K (n + 1)) =
      Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K n) *
        Nat.card 𝓀[K] := by
  haveI := finite_principalUnitsSuccQuot K n hn
  have hf : Function.Surjective
      (CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap K n) :=
    CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap_surjective K n
  have hquot : Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K (n + 1) ⧸
      MonoidHom.ker (CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap K n)) =
      Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K n) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hf).toEquiv
  have hker : Nat.card (MonoidHom.ker
      (CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap K n)) =
      Nat.card (PrincipalUnitsSuccQuot K n) := by
    have hinj :=
      CyclicCohomology.principalUnitsSuccQuotToIntegerUnitsModPrincipalUnitsSucc_injective K n
    have hrange :=
      CyclicCohomology.principalUnitsSuccQuotToIntegerUnitsModPrincipalUnitsSucc_range_eq_ker K n
    have e := MonoidHom.ofInjective hinj
    rw [← hrange]
    exact (Nat.card_congr e.toEquiv).symm
  calc Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K (n + 1))
      = Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K (n + 1) ⧸
          MonoidHom.ker (CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap K n)) *
        Nat.card (MonoidHom.ker
          (CyclicCohomology.integerUnitsModPrincipalUnitsSuccMap K n)) :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup _
    _ = Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K n) *
          Nat.card 𝓀[K] := by
        rw [hquot, hker, principalUnitsSuccQuot_card_eq_residue K n hn]

/-- The cardinality of the integer-unit level quotient. -/
theorem card_integerUnitsModPrincipalUnits
    (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (CyclicCohomology.IntegerUnitsModPrincipalUnitsAtLevel K m) =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    rw [Nat.add_sub_cancel, pow_zero, mul_one]
    exact card_integerUnitsModPrincipalUnits_one K
  | succ k ih =>
    rw [card_integerUnitsModPrincipalUnits_succ K (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)), ih]
    have e1 : k + 1 - 1 = k := by omega
    have e2 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [e1, e2, pow_succ]
    ring

/-- The index of the standard subgroup `⟨ϖ⟩ ⊔ U^(m)` in `Kˣ`. -/
theorem uniformizerPrincipalSubgroup_index
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (m : ℕ) (hm : 1 ≤ m) :
    (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 m).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (m - 1) := by
  rw [uniformizerPrincipalSubgroup_index_eq_card_integerUnitsMod K ϖ hϖ m]
  exact card_integerUnitsModPrincipalUnits K m hm

end UnitQuotientCard

/-- Subgroups with an inclusion and equal nonzero finite indices are
equal. -/
theorem eq_of_le_of_index_eq_pos {G : Type*} [Group G] {H N : Subgroup G}
    [H.Normal] [N.Normal] (hle : H ≤ N) (hfin : N.index ≠ 0)
    (h : H.index = N.index) : N = H := by
  have h3 := QuotientGroup.quotientQuotientEquivQuotient H N hle
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (N.map (QuotientGroup.mk' H))
  rw [Nat.card_congr h3.toEquiv] at hcard
  -- hcard : Nat.card (G ⧸ H) = Nat.card (G ⧸ N) * Nat.card ↥(N.map (mk' H))
  have e1 : Nat.card (G ⧸ H) = H.index := (Subgroup.index_eq_card H).symm
  have e2 : Nat.card (G ⧸ N) = N.index := (Subgroup.index_eq_card N).symm
  rw [e1, e2, ← h] at hcard
  -- hcard : H.index = H.index * Nat.card ↥(N.map (mk' H))
  have hfin' : H.index ≠ 0 := by rw [h]; exact hfin
  have hpos : 0 < H.index := Nat.pos_of_ne_zero hfin'
  have h1 : Nat.card ↥(N.map (QuotientGroup.mk' H)) = 1 :=
    Nat.mul_left_cancel hpos (by rw [mul_one]; exact hcard.symm)
  have hbot : N.map (QuotientGroup.mk' H) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h1
    haveI : Subsingleton ↥(N.map (QuotientGroup.mk' H)) := hsub
    exact Subtype.ext_iff.mp
      (Subsingleton.elim (⟨x, hx⟩ : ↥(N.map (QuotientGroup.mk' H))) 1)
  have hNH : N ≤ H := by
    intro x hx
    have hmem : QuotientGroup.mk' H x ∈ N.map (QuotientGroup.mk' H) := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hxk : x ∈ (QuotientGroup.mk' H).ker := MonoidHom.mem_ker.mpr hmem
    rwa [QuotientGroup.ker_mk'] at hxk
  exact le_antisymm hNH hle

section RamifiedFactor

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- The ramified (Lubin–Tate) factor of the local existence theorem:
the sharp norm containment, discharged via the transported model
computation and the index equality. -/
theorem ramifiedFactorInput (p : ℕ) [Fact p.Prime] [CharP K p] :
    NT0349Scratch.RamifiedFactorInput K := by
  intro ϖ hϖ m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  haveI : Fact (Irreducible (transportedPrim p K ϖ hϖ n)) :=
    ⟨transportedPrim_irreducible p K ϖ hϖ n⟩
  let T := transportTarget p K ϖ hϖ n
  haveI hfin : FiniteDimensional K ↥T :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨transportedPrim p K ϖ hϖ n, transportedPrim_monic p K ϖ hϖ n,
        aeval_transportedRoot p K ϖ hϖ n⟩)
  -- Galois and abelian transport to the target field.
  have hgalT : IsGalois K ↥T :=
    (adjoinRootAlgEquivTarget p K ϖ hϖ n).transfer_galois.mp
      (adjoinRoot_isGalois p K ϖ hϖ n)
  have hcomm : ∀ σ τ : (↥T ≃ₐ[K] ↥T), σ * τ = τ * σ := by
    haveI : IsMulCommutative
        Gal(AdjoinRoot (transportedPrim p K ϖ hϖ n)/K) :=
      (adjoinRoot_isAbelianGalois p K ϖ hϖ n).toIsMulCommutative
    intro σ τ
    apply (AlgEquiv.autCongr (adjoinRootAlgEquivTarget p K ϖ hϖ n)).symm.injective
    show (AlgEquiv.autCongr (adjoinRootAlgEquivTarget p K ϖ hϖ n)).symm (σ * τ) =
      (AlgEquiv.autCongr (adjoinRootAlgEquivTarget p K ϖ hϖ n)).symm (τ * σ)
    rw [map_mul, map_mul]
    exact mul_comm _ _
  haveI : IsMulCommutative Gal(↥T/K) := ⟨⟨hcomm⟩⟩
  haveI : IsGalois K ↥T := hgalT
  haveI hab : IsAbelianGalois K ↥T := ⟨⟩
  -- finrank of the target field.
  have hfr : Module.finrank K ↥T = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
    letI := transportedAlgebra p K ϖ hϖ n
    have e1 := modelFieldAlgEquivAdjoinRootK p K ϖ hϖ n
    have e2 := adjoinRootAlgEquivTarget p K ϖ hϖ n
    have h1 : Module.finrank K ↥T =
        Module.finrank K (AdjoinRoot (transportedPrim p K ϖ hϖ n)) :=
      (LinearEquiv.finrank_eq e2.toLinearEquiv).symm
    have h2 : Module.finrank K (AdjoinRoot (transportedPrim p K ϖ hϖ n)) =
        Module.finrank K (modelFieldOf K n) :=
      (LinearEquiv.finrank_eq e1.toLinearEquiv).symm
    rw [h1, h2]
    exact transported_finrank p K ϖ hϖ n
  -- index of the norm subgroup.
  have hidx : (ClassFieldTheory.fieldNormSubgroup K ↥T).index =
      Module.finrank K ↥T :=
    NT0349ActualCharacterRealization.actual_norm_subgroup_index_eq_finrank K ↥T
      (IntermediateField.val T)
  -- index of the standard subgroup.
  have hH : (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
    rw [uniformizerPrincipalSubgroup_index K ϖ hϖ (n + 1)
      (Nat.succ_le_succ (Nat.zero_le n)), Nat.add_sub_cancel]
  -- the model containment, transported.
  have hle : NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 (n + 1) ≤
      ClassFieldTheory.fieldNormSubgroup K ↥T :=
    standardSubgroup_le_normSubgroup_target p K ϖ hϖ n
  -- indices coincide and are nonzero.
  have hidxeq : (ClassFieldTheory.fieldNormSubgroup K ↥T).index =
      (NT0349PowerSeparation.uniformizerPrincipalSubgroup K ϖ 1 (n + 1)).index := by
    rw [hidx, hfr, hH]
  have hq2 : 2 ≤ Nat.card 𝓀[K] := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hNpos : (ClassFieldTheory.fieldNormSubgroup K ↥T).index ≠ 0 := by
    rw [hidx, hfr]
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero n (by omega))
  have heq := eq_of_le_of_index_eq_pos hle hNpos hidxeq.symm
  -- heq : fieldNormSubgroup K ↥T = uniformizerPrincipalSubgroup K ϖ 1 (n+1)
  exact ⟨T, hfin, hab, le_of_eq heq⟩

end RamifiedFactor

end
end NT0349RamifiedFactor

#print axioms NT0349RamifiedFactor.ramifiedFactorInput


end NT0349Inline_NT0349RamifiedFactor


/-! ===== inlined from `NT0349Capstone.lean` ===== -/

section NT0349Inline_NT0349Capstone

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0349Scratch
open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The full NT-0349 statement, conditional ONLY on the ramified Lubin–Tate
factor `RamifiedFactorInput` (the sharp norm containment
`N(T/K) ⊆ ⟨ϖ⟩ × U^(m)` for a finite abelian extension).  The statement text is
identical to
`Neukirch_ANT_V_3_Ex5.Neukirch.Chapter5.Exercises.exercise_3_5`. -/
theorem exercise_3_5_of_ramifiedFactor (hram : RamifiedFactorInput K) (n : ℕ) :
    (∀ x a,
      primeFieldTruncatedWittMap p n
          (artinSchreierWittRootField p K n x)
          (wittNormResidueSymbol p K n x a) =
        artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a)) ∧
    (∀ x y a, wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n y a) ∧
    (∀ x a b, wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b) ∧
    (∀ x a, wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a) ∧
    (∀ x, (∀ a, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K) ∧
    (∀ a, (∀ x, wittNormResidueSymbol p K n x a = 0) ↔
      IsPpowUnit K p n a) :=
  exercise_3_5_conditional
    (localExistenceInput_of_factors unramifiedFactorInput hram) n

end
end NT0349Scratch

#print axioms NT0349Scratch.exercise_3_5_of_ramifiedFactor


end NT0349Inline_NT0349Capstone

/-! ===== final Bench target wrapper ===== -/

namespace Neukirch_ANT_V_3_Ex5

namespace Neukirch.Chapter5.Exercises

open LeanNTBench.LocalField

noncomputable section

/-- §3 Exercise 5: Define, for `x ∈ W_n(K)` and `a ∈ K*`, the symbol
`[x, a] ∈ W_n(𝔽_p)` by `[x, a] = χ((a, L|K))`, where `( · , L|K)` is the norm residue
symbol and `L = K(ξ)` with `℘ξ = x`. Show:
(i) `[x, a] = (a, K(ξ)|K)ξ - ξ`;
(ii) `[x + y, a] = [x, a] + [y, a]`;
(iii) `[x, ab] = [x, a] + [x, b]`;
(iv) `[x, a] = 0 ⟺ a ∈ N_{K(ξ)|K} K(ξ)*`;
(v) `[x, a] = 0` for all `a ∈ K* ⟺ x ∈ ℘ W_n(K)`;
(vi) `[x, a] = 0` for all `x ∈ W_n(K) ⟺ a ∈ K*^{pⁿ}`. -/
theorem exercise_3_5
    {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : ℕ) :
    (∀ x a,
      primeFieldTruncatedWittMap p n
          (artinSchreierWittRootField p K n x)
          (wittNormResidueSymbol p K n x a) =
        artinSchreierWittDisplacement p K n x (wittLocalArtinHom p K n x a)) ∧
    (∀ x y a, wittNormResidueSymbol p K n (x + y) a =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n y a) ∧
    (∀ x a b, wittNormResidueSymbol p K n x (a * b) =
      wittNormResidueSymbol p K n x a +
        wittNormResidueSymbol p K n x b) ∧
    (∀ x a, wittNormResidueSymbol p K n x a = 0 ↔
      IsArtinSchreierWittRootNorm p K n x a) ∧
    (∀ x, (∀ a, wittNormResidueSymbol p K n x a = 0) ↔
      x ∈ artinSchreierWittRange p n K) ∧
    (∀ a, (∀ x, wittNormResidueSymbol p K n x a = 0) ↔
      IsPpowUnit K p n a) :=
  NT0349Scratch.exercise_3_5_of_ramifiedFactor
    (NT0349RamifiedFactor.ramifiedFactorInput K p) n

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex5

#print axioms Neukirch_ANT_V_3_Ex5.Neukirch.Chapter5.Exercises.exercise_3_5
