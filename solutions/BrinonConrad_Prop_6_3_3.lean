/- @problem
id:          NT-0132
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_3.lean
status:      in-review
targets:     prop_6_3_3, prop_6_3_3_tensor, prop_6_3_3_dual
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/142
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_6_3_3


namespace PAdicHodge.Section06

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

/-- [def:6.2.x] A *filtered vector space* over a field `F` (an object of `Fil_F`, building on
Definition 4.1.1): a finite-dimensional `F`-vector space `D` with a decreasing `ℤ`-indexed
filtration by subspaces that is *exhaustive* (`Fil^i = D` for `i ≪ 0`) and *separated*
(`Fil^i = 0` for `i ≫ 0`). In the finite-dimensional setting these two finite conditions are
equivalent to `⨆ᵢ Fil^i = ⊤` and `⨅ᵢ Fil^i = ⊥`, and we record the latter sup/inf forms. -/
structure FilteredVectorSpace (F : Type*) [Field F]
    (D : Type*) [AddCommGroup D] [Module F D] [Module.Finite F D] where
  /-- the filtration `Fil^i(D)`. -/
  Fil : ℤ → Submodule F D
  /-- decreasing: `Fil^{i+1} ⊆ Fil^i`. -/
  decreasing : ∀ i : ℤ, Fil (i + 1) ≤ Fil i
  /-- exhaustive: `Fil^i = D` for sufficiently negative `i`. -/
  exhaustive : ∃ a : ℤ, ∀ i : ℤ, i ≤ a → Fil i = ⊤
  /-- separated: `Fil^i = 0` for sufficiently positive `i`. -/
  separated : ∃ b : ℤ, ∀ i : ℤ, b ≤ i → Fil i = ⊥

/-- [def:6.2.x] A *short exact sequence* in `Fil_F`,
`0 → D' →[i] D →[p] D'' → 0`: short exact as vector spaces, with for every `n ∈ ℤ` the induced
sequence `0 → Fil^n D' → Fil^n D → Fil^n D'' → 0` short exact (equation (6.2.1)). This is
equivalent to `D'` carrying the subspace filtration and `D''` the quotient filtration. -/
def IsFilteredSES {F : Type*} [Field F]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D'' : Type*} [AddCommGroup D''] [Module F D''] [Module.Finite F D'']
    (FD' : FilteredVectorSpace F D') (FD : FilteredVectorSpace F D)
    (FD'' : FilteredVectorSpace F D'')
    (i : D' →ₗ[F] D) (p : D →ₗ[F] D'') : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p ∧
  ∀ n : ℤ,
    (FD'.Fil n).map i = LinearMap.range i ⊓ FD.Fil n ∧
    (FD.Fil n).map p = FD''.Fil n

/-- [def:6.2.2] The *tensor product* `D ⊗ D'` in `Fil_F`: underlying space `D ⊗_F D'`, with
filtration `Fil^n(D ⊗ D') = ∑_{p+q=n} Fil^p(D) ⊗_F Fil^q(D')`. We define this filtration as
the supremum over pairs `(p,q)` with `p + q = n` of the images of `Fil^p D ⊗ Fil^q D'`. -/
noncomputable def tensorFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    ℤ → Submodule F (D ⊗[F] D') :=
  fun n => ⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
    LinearMap.range
      (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2))

/-- [def:6.2.2] The tensor product filtration is exhaustive and separated, so `D ⊗ D'`
is again an object of `Fil_F`. We package it as a `FilteredVectorSpace`. -/
noncomputable def def_6_2_2_tensor {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    FilteredVectorSpace F (D ⊗[F] D') where
  Fil := tensorFil FD FD'
  decreasing := by
    intro i
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i + 1)⟩
    -- map the summand `(p, q)` with `p+q=i+1` to the summand `(p, q-1)` with `p+(q-1)=i`
    have hmono :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil q))
          ≤ LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil (q - 1))) := by
      refine TensorProduct.range_mapIncl_mono le_rfl ?_
      have := FD'.decreasing (q - 1)
      simpa using this
    refine le_trans hmono ?_
    refine le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
      LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
      ⟨(p, q - 1), by omega⟩
  exhaustive := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    obtain ⟨aD', haD'⟩ := FD'.exhaustive
    refine ⟨aD + aD', ?_⟩
    intro i hi
    refine top_le_iff.mp ?_
    -- the single summand `(aD, i - aD)` is already `⊤`
    have hsum :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD)))
          ≤ tensorFil FD FD' i :=
      le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
        LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
        ⟨(aD, i - aD), by omega⟩
    have hFD : FD.Fil aD = ⊤ := haD aD le_rfl
    have hFD' : FD'.Fil (i - aD) = ⊤ := haD' (i - aD) (by omega)
    have htop :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD))) = ⊤ := by
      rw [hFD, hFD', TensorProduct.range_mapIncl,
        TensorProduct.map₂_mk_top_top_eq_top]
    rw [htop] at hsum
    exact hsum
  separated := by
    obtain ⟨bD, hbD⟩ := FD.separated
    obtain ⟨bD', hbD'⟩ := FD'.separated
    refine ⟨bD + bD', ?_⟩
    intro i hi
    refine le_bot_iff.mp ?_
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i)⟩
    -- since `p + q = i ≥ bD + bD'`, either `p ≥ bD` or `q ≥ bD'`
    rcases le_or_gt bD p with hp | hp
    · have : FD.Fil p = ⊥ := hbD p hp
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_left]
    · have hq : bD' ≤ q := by omega
      have : FD'.Fil q = ⊥ := hbD' q hq
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_right]

/-- [def:6.2.2] The *dual* `D^∨` of `D ∈ Fil_F`: underlying space `Hom_F(D, F)` with
`Fil^i(D^∨) = (Fil^{1-i} D)^⊥ = {ℓ | Fil^{1-i}(D) ⊆ ker ℓ}`. The shift `1 - i` (rather than
`-i`) ensures `F[0]^∨ = F[0]`. -/
noncomputable def dualFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) :
    FilteredVectorSpace F (Module.Dual F D) where
  Fil := fun i => (FD.Fil (1 - i)).dualAnnihilator
  decreasing := by
    intro i
    -- `1 - (i+1) ≤ 1 - i`, so `FD.Fil (1-(i+1)) ≤ FD.Fil (1-i)`; `dualAnnihilator` is antitone
    apply Submodule.dualAnnihilator_anti
    have := FD.decreasing (1 - (i + 1))
    have h : (1 : ℤ) - (i + 1) + 1 = 1 - i := by ring
    rw [h] at this
    exact this
  exhaustive := by
    obtain ⟨bD, hbD⟩ := FD.separated
    refine ⟨1 - bD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊥ := hbD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_bot]
  separated := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    refine ⟨1 - aD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊤ := haD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_top]

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D)/Fil^{i+1}(D)` of a filtered vector space. -/
abbrev grPiece {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (i : ℤ) : Type _ :=
  FD.Fil i ⧸ (Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1)))

/-- A usable interface for an adapted homogeneous basis of a finite filtered space.
The vector `b j` has filtration degree `weight j`, and membership in a filtration
piece is read coefficientwise from those weights. -/
structure AdaptedBasis (F D : Type*) [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) where
  ι : Type
  finite_ι : Fintype ι
  decEq_ι : DecidableEq ι
  b : Module.Basis ι F D
  weight : ι → ℤ
  mem_fil_iff : ∀ n x,
    x ∈ FD.Fil n ↔ ∀ j, b.repr x j ≠ 0 → n ≤ weight j

attribute [instance] AdaptedBasis.finite_ι AdaptedBasis.decEq_ι

private theorem gr_finrank_eq_sub_fil_finrank_local
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (i : ℤ) :
    Module.finrank F (grPiece FD i) =
      Module.finrank F (FD.Fil i) - Module.finrank F (FD.Fil (i + 1)) := by
  let N := Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1))
  have hle : FD.Fil (i + 1) ≤ FD.Fil i := FD.decreasing i
  have he : N ≃ₗ[F] FD.Fil (i + 1) := Submodule.comapSubtypeEquivOfLe hle
  have hq := Submodule.finrank_quotient_add_finrank (R := F) (M := FD.Fil i) N
  change Module.finrank F (grPiece FD i) + Module.finrank F N = _ at hq
  rw [LinearEquiv.finrank_eq he] at hq
  omega

theorem AdaptedBasis.fil_eq_span
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    {FD : FilteredVectorSpace F D} (A : AdaptedBasis F D FD) (n : ℤ) :
    FD.Fil n = Submodule.span F (A.b '' {j | n ≤ A.weight j}) := by
  apply le_antisymm
  · intro x hx
    rw [← A.b.sum_repr x]
    apply Submodule.sum_mem
    intro j hj
    by_cases hc : A.b.repr x j = 0
    · simp [hc]
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨j, A.mem_fil_iff n x |>.mp hx j hc, rfl⟩
  · apply Submodule.span_le.2
    intro x hx
    rcases hx with ⟨j, hj, rfl⟩
    apply (A.mem_fil_iff n (A.b j)).2
    intro k hk
    have hkj : k = j := by
      by_contra hne
      exact hk (by simp [hne])
    simpa [hkj] using hj

/-- The dimension of a filtration piece in an adapted basis is the number of
basis vectors whose weight is at least the filtration index. -/
theorem AdaptedBasis.finrank_fil
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    {FD : FilteredVectorSpace F D} (A : AdaptedBasis F D FD) (n : ℤ) :
    Module.finrank F (FD.Fil n) = (Finset.univ.filter fun j => n ≤ A.weight j).card := by
  letI : DecidableEq D := Classical.decEq D
  have hfinite : (A.b '' {j | n ≤ A.weight j}).Finite := by
    exact (Set.toFinite _).image _
  letI : Fintype (A.b '' {j | n ≤ A.weight j}) := hfinite.fintype
  rw [A.fil_eq_span]
  let s : Finset A.ι := Finset.univ.filter fun j => n ≤ A.weight j
  have hli : LinearIndepOn F id (A.b '' {j | n ≤ A.weight j}) :=
    (A.b.linearIndependent.linearIndepOn _).id_image
  have hrank := finrank_span_set_eq_card hli
  rw [hrank]
  have he : (A.b '' {j | n ≤ A.weight j}).toFinset = s.image A.b := by
    ext x
    simp [s]
  rw [he, Finset.card_image_of_injective _ A.b.injective]

theorem AdaptedBasis.gr_finrank
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    {FD : FilteredVectorSpace F D} (A : AdaptedBasis F D FD) (n : ℤ) :
    Module.finrank F (grPiece FD n) =
      (Finset.univ.filter fun j => A.weight j = n).card := by
  have hgr := gr_finrank_eq_sub_fil_finrank_local FD n
  rw [hgr, A.finrank_fil n, A.finrank_fil (n + 1)]
  let hi : Finset A.ι := Finset.univ.filter fun j => n ≤ A.weight j
  let hi1 : Finset A.ι := Finset.univ.filter fun j => n + 1 ≤ A.weight j
  let heq : Finset A.ι := Finset.univ.filter fun j => A.weight j = n
  have hdisj : Disjoint hi1 heq := by
    rw [Finset.disjoint_left]
    intro j hj1 hjeq
    simp only [hi1, heq, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hjeq
    omega
  have hunion : hi1 ∪ heq = hi := by
    ext j
    simp only [hi, hi1, heq, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  change hi.card - hi1.card = heq.card
  omega


/-- Counting tensor-basis vectors of total weight `n` is the convolution of the
counts in the two factors. This is the finite combinatorial identity underlying
the graded-dimension formula. -/
theorem AdaptedBasis.card_weight_add_eq_finsum_mul
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD') (n : ℤ) :
    (Finset.univ.filter fun jk : A.ι × A'.ι =>
        A.weight jk.1 + A'.weight jk.2 = n).card =
      ∑ᶠ i : ℤ,
        (Finset.univ.filter fun j => A.weight j = i).card *
          (Finset.univ.filter fun k => A'.weight k = n - i).card := by
  classical
  let s : Finset (A.ι × A'.ι) := Finset.univ.filter fun jk =>
    A.weight jk.1 + A'.weight jk.2 = n
  let t : Finset ℤ := Finset.univ.image A.weight
  have hs := Finset.sum_card_fiberwise_eq_card_filter s t (fun jk => A.weight jk.1)
  have hmaps : ∀ jk ∈ s, A.weight jk.1 ∈ t := by
    intro jk hjk
    simp [t]
  have hcard : s.card = ∑ i ∈ t, (s.filter fun jk => A.weight jk.1 = i).card := by
    rw [hs]
    congr 1
    exact (Finset.filter_true_of_mem hmaps).symm
  have hfiber (i : ℤ) :
      (s.filter fun jk => A.weight jk.1 = i).card =
        (Finset.univ.filter fun j => A.weight j = i).card *
          (Finset.univ.filter fun k => A'.weight k = n - i).card := by
    rw [← Finset.card_product]
    congr 1
    ext jk
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨hsum, hw⟩
      constructor
      · exact hw
      · omega
    · rintro ⟨hw, hw'⟩
      constructor <;> omega
  rw [finsum_eq_sum_of_support_subset (s := t)]
  · change s.card = _
    rw [hcard]
    apply Finset.sum_congr rfl
    intro i hi
    exact hfiber i
  · intro i hi
    simp only [Function.mem_support] at hi
    have hfirst : (Finset.univ.filter fun j => A.weight j = i).card ≠ 0 := by
      intro hz
      simp [hz] at hi
    rw [Finset.card_ne_zero] at hfirst
    rcases hfirst with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩



/-- In adapted bases, the tensor product filtration is the span of tensor basis
vectors whose total weight is at least the filtration index. -/
theorem AdaptedBasis.tensorFil_eq_span
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD') (n : ℤ) :
    tensorFil FD FD' n =
      Submodule.span F ((A.b.tensorProduct A'.b) ''
        {jk | n ≤ A.weight jk.1 + A'.weight jk.2}) := by
  simp_rw [tensorFil, TensorProduct.range_mapIncl, A.fil_eq_span,
    A'.fil_eq_span, Submodule.map₂_span_span, Submodule.iSup_span]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image2, Set.mem_image, Set.mem_setOf_eq,
    Module.Basis.tensorProduct_apply']
  constructor
  · rintro ⟨pq, u, ⟨j, hj, rfl⟩, v, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨(j, k), ?_, rfl⟩
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    dsimp at hj hk ⊢
    omega
  · rintro ⟨⟨j, k⟩, hjk, rfl⟩
    refine ⟨⟨(A.weight j, n - A.weight j), by omega⟩,
      A.b j, ⟨j, le_rfl, rfl⟩, A'.b k, ⟨k, ?_, rfl⟩, rfl⟩
    dsimp at hjk ⊢
    omega


/-- The tensor product of adapted bases is adapted to the tensor filtration,
with total weight. -/
noncomputable def AdaptedBasis.tensorProduct
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD') :
    AdaptedBasis F (D ⊗[F] D') (def_6_2_2_tensor FD FD') where
  ι := A.ι × A'.ι
  finite_ι := inferInstance
  decEq_ι := inferInstance
  b := A.b.tensorProduct A'.b
  weight := fun jk => A.weight jk.1 + A'.weight jk.2
  mem_fil_iff := by
    intro n x
    rw [show (def_6_2_2_tensor FD FD').Fil n = tensorFil FD FD' n from rfl,
      A.tensorFil_eq_span A' n, Module.Basis.mem_span_image]
    constructor
    · intro hs jk hjk
      exact hs (by simpa [Finsupp.mem_support_iff] using hjk)
    · intro h jk hjk
      apply h jk
      simpa [Finsupp.mem_support_iff] using hjk

/-- Graded dimensions of a tensor product are the convolution of the graded
dimensions of its factors. -/
theorem AdaptedBasis.tensor_gr_finrank
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD') (n : ℤ) :
    Module.finrank F (grPiece (def_6_2_2_tensor FD FD') n) =
      ∑ᶠ i : ℤ,
        Module.finrank F (grPiece FD i) *
          Module.finrank F (grPiece FD' (n - i)) := by
  rw [(A.tensorProduct A').gr_finrank n]
  change (Finset.univ.filter fun jk : A.ι × A'.ι =>
    A.weight jk.1 + A'.weight jk.2 = n).card = _
  rw [A.card_weight_add_eq_finsum_mul A' n]
  apply finsum_congr
  intro i
  rw [A.gr_finrank i, A'.gr_finrank (n - i)]


/-- Reindex an additive convolution by the fiber of addition. -/
def addFiberEquiv (n : ℤ) : ℤ ≃ {pq : ℤ × ℤ // pq.1 + pq.2 = n} where
  toFun i := ⟨(i, n - i), by omega⟩
  invFun pq := pq.1.1
  left_inv i := rfl
  right_inv pq := by
    apply Subtype.ext
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    dsimp
    congr 1
    omega

/-- The graded tensor dimension formula with the book's pair-indexed fiber
notation. -/
theorem AdaptedBasis.tensor_gr_finrank_fiber
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD') (n : ℤ) :
    Module.finrank F (grPiece (def_6_2_2_tensor FD FD') n) =
      ∑ᶠ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        Module.finrank F (grPiece FD pq.1.1) *
          Module.finrank F (grPiece FD' pq.1.2) := by
  rw [A.tensor_gr_finrank A' n]
  rw [← finsum_comp_equiv (addFiberEquiv n)]
  apply finsum_congr
  intro i
  rfl

/-- Once the tensor filtration is identified coefficientwise in the tensor
product basis, the desired graded-dimension convolution follows formally. -/
theorem tensor_gr_finrank_of_mem_fil_iff
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {FD : FilteredVectorSpace F D} {FD' : FilteredVectorSpace F D'}
    (A : AdaptedBasis F D FD) (A' : AdaptedBasis F D' FD')
    (hmem : ∀ n x,
      x ∈ (def_6_2_2_tensor FD FD').Fil n ↔
        ∀ jk, (A.b.tensorProduct A'.b).repr x jk ≠ 0 →
          n ≤ A.weight jk.1 + A'.weight jk.2)
    (n : ℤ) :
    Module.finrank F (grPiece (def_6_2_2_tensor FD FD') n) =
      ∑ᶠ i : ℤ,
        Module.finrank F (grPiece FD i) *
          Module.finrank F (grPiece FD' (n - i)) := by
  let At : AdaptedBasis F (D ⊗[F] D') (def_6_2_2_tensor FD FD') := {
    ι := A.ι × A'.ι
    finite_ι := inferInstance
    decEq_ι := inferInstance
    b := A.b.tensorProduct A'.b
    weight := fun jk => A.weight jk.1 + A'.weight jk.2
    mem_fil_iff := hmem }
  rw [At.gr_finrank n, A.card_weight_add_eq_finsum_mul A' n]
  apply finsum_congr
  intro i
  rw [A.gr_finrank i, A'.gr_finrank (n - i)]
theorem FilteredVectorSpace.fil_antitone
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) : Antitone FD.Fil := by
  exact antitone_int_of_succ_le FD.decreasing

/-- Every exhaustive separated integer filtration admits strict finite bounds. -/
theorem FilteredVectorSpace.exists_strict_bounds
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) :
    ∃ a b : ℤ, a < b ∧ FD.Fil a = ⊤ ∧ FD.Fil b = ⊥ := by
  obtain ⟨a₀, ha₀⟩ := FD.exhaustive
  obtain ⟨b₀, hb₀⟩ := FD.separated
  let a := min a₀ (b₀ - 1)
  let b := max b₀ (a + 1)
  refine ⟨a, b, ?_, ha₀ a (min_le_left _ _), hb₀ b (le_max_left _ _)⟩
  dsimp [b]
  exact lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)

/-- The next filtration step, viewed as a subspace of the current step. -/
def FilteredVectorSpace.nextInside
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) : Submodule F (FD.Fil n) :=
  (FD.Fil (n + 1)).comap (FD.Fil n).subtype

/-- Choose a complement to `Fil^(n+1)` inside `Fil^n`. -/
noncomputable def FilteredVectorSpace.stepComplement
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) : Submodule F (FD.Fil n) :=
  Classical.choose (FD.nextInside n).exists_isCompl

theorem FilteredVectorSpace.isCompl_nextInside_stepComplement
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) :
    IsCompl (FD.nextInside n) (FD.stepComplement n) :=
  Classical.choose_spec (FD.nextInside n).exists_isCompl

theorem FilteredVectorSpace.nextInside_sup_stepComplement
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) :
    FD.nextInside n ⊔ FD.stepComplement n = ⊤ :=
  (FD.isCompl_nextInside_stepComplement n).sup_eq_top

theorem FilteredVectorSpace.nextInside_inf_stepComplement
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) :
    FD.nextInside n ⊓ FD.stepComplement n = ⊥ :=
  (FD.isCompl_nextInside_stepComplement n).inf_eq_bot

/-- Each step is generated by the following step and its chosen complement. -/
theorem FilteredVectorSpace.fil_eq_next_sup_stepComplement
    {F D : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (n : ℤ) :
    FD.Fil n = FD.Fil (n + 1) ⊔
      (FD.stepComplement n).map (FD.Fil n).subtype := by
  have h := FD.nextInside_sup_stepComplement n
  apply_fun fun S : Submodule F (FD.Fil n) =>
    S.map (FD.Fil n).subtype at h
  rw [Submodule.map_sup, Submodule.map_top,
    Submodule.range_subtype] at h
  have hnext : (FD.nextInside n).map (FD.Fil n).subtype = FD.Fil (n + 1) := by
    change ((FD.Fil (n + 1)).comap (FD.Fil n).subtype).map
      (FD.Fil n).subtype = FD.Fil (n + 1)
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr (FD.decreasing n)]
  rw [hnext] at h
  exact h.symm

end PAdicHodge.Section06
end BrinonConrad_Prop_6_3_3

namespace Module.Basis

/-- In the basis obtained by adjoining a quotient basis to a submodule basis,
the old basis vectors span exactly the submodule. -/
theorem span_sumQuot_inl
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
    {W : Submodule F D} {ι κ : Type*}
    (bW : Basis ι F W) (bQ : Basis κ F (D ⧸ W)) :
    Submodule.span F ((sumQuot bW bQ) '' Set.range Sum.inl) = W := by
  rw [show (sumQuot bW bQ) '' Set.range Sum.inl =
      Set.range (fun i => (bW i : D)) by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (sumQuot_inl bW bQ i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, ⟨i, rfl⟩, sumQuot_inl bW bQ i⟩]
  rw [show Set.range (fun i => (bW i : D)) = W.subtype '' Set.range bW by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨bW i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩]
  rw [← Submodule.map_span, bW.span_eq, Submodule.map_top,
    Submodule.range_subtype]

end Module.Basis

namespace Module.Basis

/-- In a `sumQuot` basis, a vector lies in the old subspace exactly when all
coefficients on the quotient-basis indices vanish. -/
theorem mem_iff_sumQuot_repr_inr_eq_zero
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
    {W : Submodule F D} {ι κ : Type*}
    (bW : Basis ι F W) (bQ : Basis κ F (D ⧸ W)) (x : D) :
    x ∈ W ↔ ∀ k, (sumQuot bW bQ).repr x (Sum.inr k) = 0 := by
  constructor
  · intro hx k
    exact sumQuot_repr_inr_of_mem bW bQ x hx k
  · intro h
    rw [← Module.Basis.span_sumQuot_inl bW bQ,
      Module.Basis.mem_span_image]
    intro j hj
    rcases j with i | k
    · exact ⟨i, rfl⟩
    · exact False.elim (by simpa [Finsupp.mem_support_iff, h k] using hj)

end Module.Basis

namespace Module.Basis

/-- A basis adapted to a finite decreasing chain, where the natural number
weight records the last chain term containing the basis vector. -/
structure ChainAdapted
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
    (N : ℕ) (S : Fin (N + 1) → Submodule F D) where
  ι : Type
  finite_ι : Fintype ι
  decEq_ι : DecidableEq ι
  b : Basis ι F D
  weight : ι → Fin (N + 1)
  mem_iff : ∀ k x, x ∈ S k ↔ ∀ j, b.repr x j ≠ 0 → k ≤ weight j

attribute [instance] ChainAdapted.finite_ι ChainAdapted.decEq_ι

theorem exists_chainAdapted
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
    [Module.Finite F D]
    (N : ℕ) (S : Fin (N + 1) → Submodule F D)
    (hanti : Antitone S) (htop : S 0 = ⊤) :
    Nonempty (ChainAdapted N S) := by
  induction N generalizing D with
  | zero =>
      let b := Module.finBasis F D
      exact ⟨{
        ι := Fin (Module.finrank F D)
        finite_ι := inferInstance
        decEq_ι := Classical.decEq _
        b := b
        weight := fun _ => 0
        mem_iff := by
          intro k x
          have hk : k = 0 := Fin.eq_zero k
          subst k
          simp [htop] }⟩
  | succ N ih =>
      let W : Submodule F D := S ⟨1, by omega⟩
      let T : Fin (N + 1) → Submodule F W := fun k =>
        (S ⟨k.val + 1, by omega⟩).comap W.subtype
      have hTanti : Antitone T := by
        intro k l hkl
        exact Submodule.comap_mono (hanti (by simpa [T] using hkl))
      have hTtop : T 0 = ⊤ := by
        apply top_unique
        intro x hx
        change (x : D) ∈ S ⟨0 + 1, by omega⟩
        exact x.property
      obtain ⟨A⟩ := ih T hTanti hTtop
      let bQ := Module.finBasis F (D ⧸ W)
      let b := A.b.sumQuot bQ
      let wt : A.ι ⊕ Fin (Module.finrank F (D ⧸ W)) → Fin (N + 2) := fun j =>
        match j with
        | Sum.inl i => ⟨(A.weight i).val + 1, by omega⟩
        | Sum.inr _ => 0
      exact ⟨{
        ι := A.ι ⊕ Fin (Module.finrank F (D ⧸ W))
        finite_ι := inferInstance
        decEq_ι := Classical.decEq _
        b := b
        weight := wt
        mem_iff := by
          intro k x
          by_cases hk : k = 0
          · subst k
            simp [htop]
          · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (by
              intro hz
              exact hk (Fin.ext hz))
            let k' : Fin (N + 1) := ⟨k.val - 1, by omega⟩
            have hSkW : S k ≤ W := hanti (by
              change (1 : ℕ) ≤ k.val
              exact hk1)
            constructor
            · intro hx j hj
              rcases j with i | q
              · have hxW : x ∈ W := hSkW hx
                have hxT : (⟨x, hxW⟩ : W) ∈ T k' := by
                  change x ∈ S ⟨k'.val + 1, by omega⟩
                  convert hx using 2
                  ext
                  dsimp [k']
                  omega
                have hcoeff : A.b.repr (⟨x, hxW⟩ : W) i ≠ 0 := by
                  intro hz
                  apply hj
                  change (A.b.sumQuot bQ).repr x (Sum.inl i) = 0
                  rw [show x = ((⟨x, hxW⟩ : W) : D) from rfl,
                    Module.Basis.sumQuot_repr_inl, hz]
                have hw := (A.mem_iff k' ⟨x, hxW⟩).mp hxT i hcoeff
                change k.val ≤ (A.weight i).val + 1
                have hkval : k.val = k'.val + 1 := by
                  dsimp [k']
                  omega
                omega
              · exfalso
                have hxW : x ∈ W := hSkW hx
                exact hj (Module.Basis.sumQuot_repr_inr_of_mem A.b bQ x hxW q)
            · intro hc
              have hqzero : ∀ q, b.repr x (Sum.inr q) = 0 := by
                intro q
                by_contra hne
                have := hc (Sum.inr q) hne
                change k.val ≤ 0 at this
                omega
              have hxW : x ∈ W :=
                (Module.Basis.mem_iff_sumQuot_repr_inr_eq_zero A.b bQ x).mpr hqzero
              have hxT : (⟨x, hxW⟩ : W) ∈ T k' := by
                apply (A.mem_iff k' ⟨x, hxW⟩).mpr
                intro i hi
                have hi' : b.repr x (Sum.inl i) ≠ 0 := by
                  change (A.b.sumQuot bQ).repr x (Sum.inl i) ≠ 0
                  have he := Module.Basis.sumQuot_repr_inl A.b bQ
                    (⟨x, hxW⟩ : W) i
                  simpa only using he ▸ hi
                have hw := hc (Sum.inl i) hi'
                change k'.val ≤ (A.weight i).val
                change k.val ≤ (A.weight i).val + 1 at hw
                dsimp [k']
                omega
              change x ∈ S k
              change x ∈ S ⟨k'.val + 1, by omega⟩ at hxT
              convert hxT using 2
              ext
              dsimp [k']
              omega }⟩

end Module.Basis


namespace BrinonConrad_Prop_6_3_3.PAdicHodge.Section06

set_option autoImplicit false
open scoped TensorProduct

theorem FilteredVectorSpace.nonempty_adaptedBasis
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) : Nonempty (AdaptedBasis F D FD) := by
  obtain ⟨a, b, hab, ha, hb⟩ := FD.exists_strict_bounds
  let N : ℕ := (b - a).toNat
  have hN : (N : ℤ) = b - a := by
    rw [Int.toNat_of_nonneg]
    omega
  let S : Fin (N + 1) → Submodule F D := fun k => FD.Fil (a + k.val)
  have hSanti : Antitone S := by
    intro k l hkl
    apply FD.fil_antitone
    dsimp [S]
    have : (k.val : ℤ) ≤ l.val := by exact_mod_cast hkl
    omega
  have hStop : S 0 = ⊤ := by
    simpa [S] using ha
  obtain ⟨A⟩ := Module.Basis.exists_chainAdapted N S hSanti hStop
  refine ⟨{
    ι := A.ι
    finite_ι := inferInstance
    decEq_ι := inferInstance
    b := A.b
    weight := fun j => a + (A.weight j).val
    mem_fil_iff := ?_ }⟩
  intro n x
  by_cases hlo : n ≤ a
  · have htop : FD.Fil n = ⊤ := by
      apply top_unique
      calc
        ⊤ = FD.Fil a := ha.symm
        _ ≤ FD.Fil n := FD.fil_antitone hlo
    rw [htop]
    constructor
    · intro _ j hj
      exact le_trans hlo (by simp)
    · intro _
      trivial
  · have han : a < n := lt_of_not_ge hlo
    by_cases hhi : b ≤ n
    · have hbot : FD.Fil n = ⊥ := by
        apply le_bot_iff.mp
        calc
          FD.Fil n ≤ FD.Fil b := FD.fil_antitone hhi
          _ = ⊥ := hb
      rw [hbot, Submodule.mem_bot]
      constructor
      · intro hx
        subst x
        simp
      · intro hc
        apply A.b.repr.injective
        ext j
        by_contra hj
        have hj0 : A.b.repr x j ≠ 0 := by simpa using hj
        have hnweight := hc j hj0
        have hwle : a + (A.weight j).val ≤ b := by
          have hv : ((A.weight j).val : ℤ) ≤ N := by
            exact_mod_cast Nat.le_of_lt_succ (A.weight j).isLt
          rw [hN] at hv
          omega
        have : n = b := le_antisymm (le_trans hnweight hwle) hhi
        subst n
        let k : Fin (N + 1) := ⟨N, by omega⟩
        have hSkbot : S k = ⊥ := by
          change FD.Fil (a + (N : ℤ)) = ⊥
          convert hb using 1
          rw [hN]
          ring
        have hlast : N ≤ (A.weight j).val := by
          have hnweight' : (N : ℤ) ≤ (A.weight j).val := by
            rw [hN]
            omega
          exact_mod_cast hnweight'
        have heq : A.weight j = k := by
          apply Fin.ext
          exact le_antisymm (Nat.le_of_lt_succ (A.weight j).isLt) hlast
        have hbmem : A.b j ∈ S k := by
          apply (A.mem_iff k (A.b j)).mpr
          intro i hi
          have hij : i = j := by
            by_contra hne
            exact hi (by simp [hne])
          subst i
          simpa [heq]
        rw [hSkbot, Submodule.mem_bot] at hbmem
        exact (A.b.ne_zero j) hbmem
    · have hnb : n < b := lt_of_not_ge hhi
      let k : Fin (N + 1) := ⟨(n - a).toNat, by
        have hc : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
        have hcast : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
        exact_mod_cast (show ((n - a).toNat : ℤ) < (N + 1 : ℕ) by
          rw [hc, hcast, hN]
          omega)⟩
      have hkcast : ((k.val : ℕ) : ℤ) = n - a := by
        dsimp [k]
        rw [Int.toNat_of_nonneg]
        omega
      have hSn : S k = FD.Fil n := by
        dsimp [S]
        congr 1
        omega
      rw [← hSn, A.mem_iff]
      constructor
      · intro hc j hj
        have := hc j hj
        change k.val ≤ (A.weight j).val at this
        have hcast : (k.val : ℤ) ≤ (A.weight j).val := by exact_mod_cast this
        omega
      · intro hc j hj
        change k.val ≤ (A.weight j).val
        have := hc j hj
        have : (k.val : ℤ) ≤ (A.weight j).val := by omega
        exact_mod_cast this


/-- Unconditional graded-dimension convolution for the tensor filtration. -/
theorem tensor_gr_finrank_fiber
    {F D D' : Type*} [Field F]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') (n : ℤ) :
    Module.finrank F (grPiece (def_6_2_2_tensor FD FD') n) =
      ∑ᶠ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        Module.finrank F (grPiece FD pq.1.1) *
          Module.finrank F (grPiece FD' pq.1.2) := by
  let ⟨A⟩ := FD.nonempty_adaptedBasis
  let ⟨A'⟩ := FD'.nonempty_adaptedBasis
  exact A.tensor_gr_finrank_fiber A' n


section DeRham

/-- The semilinear data underlying the diagonal `G_K`-action on `B_dR ⊗_{ℚ_p} V`:
the `G`-action `actB` on the period ring `B_dR` by `ℚ_p`-algebra automorphisms
(it is **not** `B_dR`-linear), the `p`-adic representation `ρ : G →* GL(V)`, and
the fixed-field axiom `fixK` recording `K ⊆ B_dR^{G_K}` (the subfield `K` of `B_dR`
is fixed pointwise, which is what makes the invariants a `K`-vector space). The
diagonal action `g(b ⊗ v) = g(b) ⊗ g(v)` is *defined* from these data in
`DiagonalAction.act`, so it is only `ℚ_p`-linear and genuinely `B_dR`-semilinear. -/
structure DiagonalAction (Qp : Type*) [Field Qp] (K : Type*) [Field K] [Algebra Qp K]
    (BdR : Type*) [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module Qp V] : Type _ where
  /-- the `G`-action on `B_dR` by `ℚ_p`-algebra automorphisms. -/
  actB : G →* (BdR ≃ₐ[Qp] BdR)
  /-- the representation of `G` on the `ℚ_p`-vector space `V`. -/
  ρ : G →* (V ≃ₗ[Qp] V)
  /-- `G` fixes the subfield `K ⊆ B_dR` pointwise (`B_dR^{G_K} ⊇ K`). -/
  fixK : ∀ (g : G) (c : K), actB g (algebraMap K BdR c) = algebraMap K BdR c

/-- The diagonal `G`-action on `B_dR ⊗_{ℚ_p} V`, `g(b ⊗ v) = g(b) ⊗ g(v)`. It is
`ℚ_p`-linear (and `B_dR`-**semilinear**, not `B_dR`-linear). -/
noncomputable def DiagonalAction.act {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) :
    (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] V) :=
  TensorProduct.map (A.actB g).toLinearMap (A.ρ g : V →ₗ[Qp] V)

/-- Defining property of the diagonal action on pure tensors. -/
theorem DiagonalAction.act_tmul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (b : BdR) (v : V) :
    A.act g (b ⊗ₜ[Qp] v) = A.actB g b ⊗ₜ[Qp] A.ρ g v := rfl

/-- `actB g` is `K`-linear (it fixes `K` pointwise and is multiplicative). -/
theorem DiagonalAction.actB_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (b : BdR) :
    A.actB g (c • b) = c • A.actB g b := by
  rw [Algebra.smul_def, map_mul, A.fixK, Algebra.smul_def]

/-- The diagonal action commutes with the `K`-scalar action on `B_dR ⊗_{ℚ_p} V`
(through `K ⊆ B_dR`), because `G` fixes `K` pointwise. -/
theorem DiagonalAction.act_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (x : BdR ⊗[Qp] V) :
    A.act g (c • x) = c • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [TensorProduct.smul_tmul', A.act_tmul, A.actB_smul, ← TensorProduct.smul_tmul',
        A.act_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The invariants `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}` for the diagonal (semilinear)
action. This is a `K`-subspace, **not** a `B_dR`-subspace: `smul_mem'` uses exactly
the fixed-field axiom `fixK` (via `act_smul`), and would be false for `B_dR`-scalars. -/
def D_dR {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Submodule K (BdR ⊗[Qp] V) where
  carrier := {x | ∀ g : G, A.act g x = x}
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by intro c x hx g; rw [A.act_smul, hx g]

/-- [def:6.1.x] The canonical `B_dR`-linear comparison map
`α_V : B_dR ⊗_K D_dR(V) → B_dR ⊗_{ℚ_p} V`, `b ⊗ d ↦ b • d` (the base change to
`B_dR` of the `K`-linear inclusion `D_dR(V) ↪ B_dR ⊗_{ℚ_p} V`); an honest
construction, not a free variable. -/
noncomputable def alphaV {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) :
    (BdR ⊗[K] (D_dR A)) →ₗ[BdR] (BdR ⊗[Qp] V) :=
  (D_dR A).subtype.liftBaseChange BdR

/-- [def:6.1.x] `V` is *de Rham* (`B_dR`-admissible) if the comparison map `α_V` is an
isomorphism, equivalently `dim_K D_dR(V) = dim_{ℚ_p} V`. With the genuinely semilinear
diagonal action this is a nontrivial condition (in general `dim_K D_dR(V) ≤ dim_{ℚ_p} V`,
with strict inequality possible). -/
def IsDeRham {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Prop :=
  Function.Bijective (alphaV A)

end DeRham

section Filtration

variable {Qp : Type*} [Field Qp]
variable {K : Type*} [Field K] [Algebra Qp K]
variable {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]

/-- The ambient filtration `Fil^i(B_dR) ⊗_{ℚ_p} V` on `B_dR ⊗_{ℚ_p} V` induced by a
filtration `FilB` on `B_dR` (over a base field `F`, used for both `K` and `K'`): the
`F`-span of the pure tensors `b ⊗ v` with `b ∈ Fil^i(B_dR)`. The canonical filtration
on `D_dR(V)` is its pullback along `D_dR(V) ↪ B_dR ⊗ V` (§6.3:
`Fil^i(D_dR(V)) = (t^i B_dR^+ ⊗_{ℚ_p} V)^{G_K}`). -/
def filAmb {F : Type*} [Field F] [Algebra Qp F] [Algebra F BdR] [IsScalarTower Qp F BdR]
    (FilB : ℤ → Submodule F BdR) (i : ℤ) : Submodule F (BdR ⊗[Qp] V) :=
  Submodule.span F {x : BdR ⊗[Qp] V | ∃ b ∈ FilB i, ∃ v : V, x = b ⊗ₜ[Qp] v}

private def tensorMapK
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (f : V →ₗ[Qp] W) : (BdR ⊗[Qp] V) →ₗ[K] (BdR ⊗[Qp] W) where
  toFun := TensorProduct.map LinearMap.id f
  map_add' := (TensorProduct.map LinearMap.id f).map_add
  map_smul' := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, hx, hy]

private lemma filAmb_map_tensor_le
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (FilB : ℤ → Submodule K BdR) (i : ℤ) (f : V →ₗ[Qp] W) :
    (filAmb (V := V) FilB i).map (tensorMapK f) ≤
        filAmb (V := W) FilB i := by
  unfold filAmb
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
  rintro x ⟨b, hb, v, rfl⟩
  apply Submodule.subset_span
  exact ⟨b, hb, f v, rfl⟩

private lemma tensorMapK_injective
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (f : V →ₗ[Qp] W) (hf : Function.Injective f) :
    Function.Injective (tensorMapK f : (BdR ⊗[Qp] V) →ₗ[K] (BdR ⊗[Qp] W)) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma tensorMapK_surjective
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (f : V →ₗ[Qp] W) (hf : Function.Surjective f) :
    Function.Surjective (tensorMapK f : (BdR ⊗[Qp] V) →ₗ[K] (BdR ⊗[Qp] W)) := by
  exact LinearMap.lTensor_surjective BdR hf



section BrinonConrad_6_3_3

-- Adapted from the minimal-relation argument in
-- `solutions/BrinonConrad_Prop_6_3_8.lean` (NT-0134).
private theorem independent_fixed_vectors
    {K L M ι T : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    [Fintype ι] [DecidableEq ι]
    (v : ι → M) (hv : LinearIndependent K v)
    (actL : T → L → L) (honeL : ∀ τ, actL τ 1 = 1)
    (act : T → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (actL τ c) • act τ x)
    (hfixedL : ∀ c : L, (∀ τ, actL τ c = c) →
      ∃ k : K, algebraMap K L k = c)
    (hfix : ∀ τ i, act τ (v i) = v i) : LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → L),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → L := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        _ = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hrelTrans (τ : T) :
        (∑ k ∈ s, (actL τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : T) : ∀ k ∈ s.erase i, actL τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (actL τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (actL τ (d i) - d i) • v i = 0 := by
        rw [hdi, honeL, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (actL τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actL τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actL τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : T, actL τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using honeL τ
      · exact hdiff τ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedL (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K L (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        _ = ∑ k ∈ s, (algebraMap K L (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul L (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hv) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exact False.elim ((one_ne_zero (α := L)) (hdi ▸ hdizero))

private lemma DiagonalAction.act_smul_BdR
    (A : DiagonalAction Qp K BdR G V) (g : G) (b : BdR)
    (x : BdR ⊗[Qp] V) : A.act g (b • x) = A.actB g b • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
      rw [TensorProduct.smul_tmul', A.act_tmul, A.act_tmul]
      simp [map_mul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

-- Adapted from the comparison-map injectivity proof in
-- `solutions/BrinonConrad_Prop_6_3_8.lean` (NT-0134).
private theorem alphaV_injective
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b) : Function.Injective (alphaV A) := by
  classical
  let γ := Module.finBasis K (D_dR A)
  let w : Fin (Module.finrank K (D_dR A)) → BdR ⊗[Qp] V :=
    fun j => (γ j : BdR ⊗[Qp] V)
  have hwK : LinearIndependent K w := by
    exact γ.linearIndependent.map' (D_dR A).subtype
      (LinearMap.ker_eq_bot.mpr (D_dR A).subtype_injective)
  have hwB : LinearIndependent BdR w :=
    independent_fixed_vectors w hwK (fun g b => A.actB g b)
      (fun g => map_one (A.actB g))
      (fun g => (A.act g).toAddMonoidHom)
      (fun g b x => A.act_smul_BdR g b x)
      hFixed (fun g j => (γ j).property g)
  let γB := γ.baseChange BdR
  have hγ (j : Fin (Module.finrank K (D_dR A))) : alphaV A (γB j) = w j := by
    rw [Module.Basis.baseChange_apply]
    simp [alphaV, w]
  have hLIα : LinearIndependent BdR (fun j => alphaV A (γB j)) := by
    simpa only [hγ] using hwB
  intro x y hxy
  have hz : alphaV A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have hr : Finsupp.linearCombination BdR (fun j => alphaV A (γB j))
      (γB.repr (x-y)) = 0 := by
    change (Finsupp.linearCombination BdR (alphaV A ∘ γB)) (γB.repr (x-y)) = 0
    rw [Finsupp.linearCombination_linear_comp]
    simpa only [LinearMap.comp_apply, γB.linearCombination_repr] using hz
  have hc : γB.repr (x-y) = 0 := hLIα.finsuppLinearCombination_injective (by
    rw [map_zero]
    exact hr)
  exact sub_eq_zero.mp (γB.repr.injective (by simpa using hc))

private theorem isDeRham_of_finrank_eq
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    (hdim : Module.finrank K (D_dR A) = Module.finrank Qp V) :
    IsDeRham A := by
  have hinj := alphaV_injective A hFixed
  have hdimB : Module.finrank BdR (BdR ⊗[K] (D_dR A)) =
      Module.finrank BdR (BdR ⊗[Qp] V) := by
    simpa only [Module.finrank_baseChange] using hdim
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimB
    (f := alphaV A)).mp hinj⟩

private theorem finrank_invariants_le
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b) :
    Module.finrank K (D_dR A) ≤ Module.finrank Qp V := by
  have hinj := alphaV_injective A hFixed
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_baseChange] using hle

-- Adapted from `solutions/BrinonConrad_Prop_6_3_2.lean` (NT-0131).
private theorem gr_finrank_add_fil_finrank
    {D : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    (FD : FilteredVectorSpace K D) (i : ℤ) :
    Module.finrank K (grPiece FD i) + Module.finrank K (FD.Fil (i + 1)) =
      Module.finrank K (FD.Fil i) := by
  let N := Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1))
  have hle : FD.Fil (i + 1) ≤ FD.Fil i := FD.decreasing i
  have he : N ≃ₗ[K] FD.Fil (i + 1) := Submodule.comapSubtypeEquivOfLe hle
  have hq := Submodule.finrank_quotient_add_finrank (R := K) (M := FD.Fil i) N
  change Module.finrank K (grPiece FD i) + Module.finrank K N = _ at hq
  rw [LinearEquiv.finrank_eq he] at hq
  simpa [N] using hq

private theorem gr_finrank_eq_sub_fil_finrank
    {D : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    (FD : FilteredVectorSpace K D) (i : ℤ) :
    Module.finrank K (grPiece FD i) =
      Module.finrank K (FD.Fil i) - Module.finrank K (FD.Fil (i + 1)) := by
  have h := gr_finrank_add_fil_finrank FD i
  omega

private theorem gr_finrank_support_finite
    {D : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    (FD : FilteredVectorSpace K D) :
    (Function.support fun i : ℤ => Module.finrank K (grPiece FD i)).Finite := by
  obtain ⟨a, ha⟩ := FD.exhaustive
  obtain ⟨b, hb⟩ := FD.separated
  let f : ℤ → ℕ := fun i => Module.finrank K (grPiece FD i)
  have hzero_left : ∀ i, i < a → f i = 0 := by
    intro i hi
    have hi1 : i + 1 ≤ a := by omega
    have ht := ha i (le_of_lt hi)
    have ht1 := ha (i + 1) hi1
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank FD i, ht, ht1]
    simp
  have hzero_right : ∀ i, b ≤ i → f i = 0 := by
    intro i hi
    have ht := hb i hi
    have ht1 := hb (i + 1) (by omega)
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank FD i, ht, ht1]
    simp
  apply Set.Finite.subset (Set.finite_Icc a b)
  intro i hi
  change f i ≠ 0 at hi
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    exact hi (hzero_left i (lt_of_not_ge h))
  · by_contra h
    exact hi (hzero_right i (le_of_not_ge h))

private theorem filtered_finrank_eq_finsum_gr
    {F D : Type*} [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) :
    Module.finrank F D = ∑ᶠ i : ℤ, Module.finrank F (grPiece FD i) := by
  obtain ⟨a, ha⟩ := FD.exhaustive
  obtain ⟨b, hb⟩ := FD.separated
  let f : ℤ → ℕ := fun i => Module.finrank F (grPiece FD i)
  have hzero_left : ∀ i, i < a → f i = 0 := by
    intro i hi
    have hi1 : i + 1 ≤ a := by omega
    rw [show f i = Module.finrank F (grPiece FD i) from rfl,
      gr_finrank_eq_sub_fil_finrank FD i, ha i (le_of_lt hi), ha (i + 1) hi1]
    simp
  have hzero_right : ∀ i, b ≤ i → f i = 0 := by
    intro i hi
    rw [show f i = Module.finrank F (grPiece FD i) from rfl,
      gr_finrank_eq_sub_fil_finrank FD i, hb i hi, hb (i + 1) (by omega)]
    simp
  have hfinsum : (∑ᶠ i : ℤ, f i) = ∑ i ∈ Finset.Icc a b, f i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hmem
    have hmem' : i ∉ Finset.Icc a b := hmem
    simp only [Finset.mem_Icc, not_and_or, not_le] at hmem'
    rcases hmem' with hleft | hright
    · exact hi (hzero_left i hleft)
    · exact hi (hzero_right i (le_of_lt hright))
  rw [hfinsum]
  by_cases hab : a ≤ b
  · let n : ℕ := (b - a).toNat
    have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
    have hsum_range : (∑ i ∈ Finset.Icc a b, f i) =
        ∑ k ∈ Finset.range (n + 1), f (a + (k : ℤ)) := by
      apply Finset.sum_bij (fun i _ => (i - a).toNat)
      · intro i hi
        simp only [Finset.mem_range]
        rcases Finset.mem_Icc.mp hi with ⟨hia, hib⟩
        have ht : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        have hleZ : ((i - a).toNat : ℤ) ≤ (n : ℤ) := by rw [ht, hn]; omega
        exact Nat.lt_succ_iff.mpr (by exact_mod_cast hleZ)
      · intro i hi j hj hij
        rcases Finset.mem_Icc.mp hi with ⟨hia, _⟩
        rcases Finset.mem_Icc.mp hj with ⟨hja, _⟩
        have hti : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        have htj : ((j - a).toNat : ℤ) = j - a := Int.toNat_of_nonneg (by omega)
        exact by
          have hcast : ((i - a).toNat : ℤ) = ((j - a).toNat : ℤ) := by exact_mod_cast hij
          omega
      · intro k hk
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine ⟨a + (k : ℤ), ?_, ?_⟩
        · apply Finset.mem_Icc.mpr
          constructor
          · omega
          · have hkz : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk'
            rw [hn] at hkz
            omega
        · simp
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hia, _⟩
        have hti : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        congr 1
        omega
    rw [hsum_range]
    apply Nat.cast_injective (R := ℤ)
    let rankAt : ℤ → ℕ := fun j => Module.finrank F (FD.Fil j)
    let r : ℕ → ℤ := fun k => rankAt (a + (k : ℤ))
    have hdiff : ∀ k : ℕ, (f (a + (k : ℤ)) : ℤ) = r k - r (k + 1) := by
      intro k
      have h := gr_finrank_add_fil_finrank FD (a + (k : ℤ))
      have hc : (Module.finrank F (grPiece FD (a + (k : ℤ))) : ℤ) +
          (rankAt (a + (k : ℤ) + 1) : ℤ) =
          rankAt (a + (k : ℤ)) := by exact_mod_cast h
      have hdiff' : (Module.finrank F (grPiece FD (a + (k : ℤ))) : ℤ) =
          (rankAt (a + (k : ℤ)) : ℤ) - rankAt (a + (k : ℤ) + 1) := by omega
      have hi : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hr : rankAt (a + (k : ℤ) + 1) = rankAt (a + ((k + 1 : ℕ) : ℤ)) :=
        congrArg rankAt hi
      rw [hr] at hdiff'
      simpa [f, r, Nat.cast_succ] using hdiff'
    have hstart : r 0 = Module.finrank F D := by
      have hstartNat : rankAt a = Module.finrank F D := by
        dsimp [rankAt]
        rw [ha a le_rfl, finrank_top]
      simpa [r] using congrArg (fun x : ℕ => (x : ℤ)) hstartNat
    have hend : r (n + 1) = 0 := by
      have hi : a + ((n + 1 : ℕ) : ℤ) = b + 1 := by
        rw [Int.natCast_add, Int.natCast_one, hn]
        omega
      change (Module.finrank F (FD.Fil (a + ((n + 1 : ℕ) : ℤ))) : ℤ) = 0
      rw [hi, hb (b + 1) (by omega), finrank_bot]
      rfl
    symm
    calc
      ((∑ k ∈ Finset.range (n + 1), f (a + (k : ℤ)) : ℕ) : ℤ) =
          ∑ k ∈ Finset.range (n + 1), (r k - r (k + 1)) := by
            simp_rw [Nat.cast_sum, hdiff]
      _ = r 0 - r (n + 1) := Finset.sum_range_sub' r (n + 1)
      _ = Module.finrank F D := by rw [hstart, hend]; simp
  · have htopbot : (⊤ : Submodule F D) = ⊥ := by
      rw [← ha a le_rfl, hb a (le_of_not_ge hab)]
    have hdim0 : Module.finrank F D = 0 := by
      rw [← finrank_top F D, htopbot, finrank_bot]
    have hzero : ∀ i, f i = 0 := by
      intro i
      have hFil : FD.Fil i = ⊥ := by
        apply le_antisymm
        · rw [← htopbot]
          exact le_top
        · exact bot_le
      have hFil1 : FD.Fil (i + 1) = ⊥ := by
        apply le_antisymm
        · rw [← htopbot]
          exact le_top
        · exact bot_le
      rw [show f i = Module.finrank F (grPiece FD i) from rfl,
        gr_finrank_eq_sub_fil_finrank FD i, hFil, hFil1]
      simp
    simp [hzero, hdim0]

private theorem fil_finrank_eq_of_gr_finrank_eq
    {D E : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    (FD : FilteredVectorSpace K D) (FE : FilteredVectorSpace K E)
    (hgr : ∀ n : ℤ, Module.finrank K (grPiece FD n) =
      Module.finrank K (grPiece FE n)) (i : ℤ) :
    Module.finrank K (FD.Fil i) = Module.finrank K (FE.Fil i) := by
  obtain ⟨bD, hbD⟩ := FD.separated
  obtain ⟨bE, hbE⟩ := FE.separated
  let b := max bD bE
  have hbD' : ∀ j, b ≤ j → FD.Fil j = ⊥ := by
    intro j hj
    exact hbD j (le_trans (le_max_left _ _) hj)
  have hbE' : ∀ j, b ≤ j → FE.Fil j = ⊥ := by
    intro j hj
    exact hbE j (le_trans (le_max_right _ _) hj)
  by_cases hi : b ≤ i
  · rw [hbD' i hi, hbE' i hi, finrank_bot, finrank_bot]
  · have hbase : Module.finrank K (FD.Fil b) =
        Module.finrank K (FE.Fil b) := by
      rw [hbD' b le_rfl, hbE' b le_rfl, finrank_bot, finrank_bot]
    have hdown := Int.le_induction_down (m := b) (motive := fun j _ =>
      Module.finrank K (FD.Fil j) = Module.finrank K (FE.Fil j)) hbase
      (fun j hj ih => by
        have hd := gr_finrank_add_fil_finrank FD (j - 1)
        have he := gr_finrank_add_fil_finrank FE (j - 1)
        have hg := hgr (j - 1)
        have hd' : Module.finrank K (grPiece FD (j - 1)) +
            Module.finrank K (FD.Fil j) = Module.finrank K (FD.Fil (j - 1)) := by
          have hfil : Module.finrank K (FD.Fil (j - 1 + 1)) =
              Module.finrank K (FD.Fil j) :=
            congrArg (fun s : Submodule K D => Module.finrank K s)
              (congrArg FD.Fil (by omega))
          rw [hfil] at hd
          exact hd
        have he' : Module.finrank K (grPiece FE (j - 1)) +
            Module.finrank K (FE.Fil j) = Module.finrank K (FE.Fil (j - 1)) := by
          have hfil : Module.finrank K (FE.Fil (j - 1 + 1)) =
              Module.finrank K (FE.Fil j) :=
            congrArg (fun s : Submodule K E => Module.finrank K s)
              (congrArg FE.Fil (by omega))
          rw [hfil] at he
          exact he
        omega)
    exact hdown i (le_of_lt (lt_of_not_ge hi))

private theorem dualFil_gr_finrank
    {D : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    (FD : FilteredVectorSpace K D) (n : ℤ) :
    Module.finrank K (grPiece (dualFil FD) n) =
      Module.finrank K (grPiece FD (-n)) := by
  have hdual_n := Subspace.finrank_add_finrank_dualAnnihilator_eq (FD.Fil (1 - n))
  have hdual_succ := Subspace.finrank_add_finrank_dualAnnihilator_eq (FD.Fil (-n))
  have hdual_gr := gr_finrank_add_fil_finrank (dualFil FD) n
  have horig_gr := gr_finrank_add_fil_finrank FD (-n)
  have hn : 1 - (n + 1) = -n := by ring
  have hn' : -n + 1 = 1 - n := by ring
  change Module.finrank K (FD.Fil (1 - n)) +
      Module.finrank K ((dualFil FD).Fil n) = Module.finrank K D at hdual_n
  have hdual_succ' : Module.finrank K (FD.Fil (-n)) +
      Module.finrank K ((dualFil FD).Fil (n + 1)) = Module.finrank K D := by
    have hfil : Module.finrank K ((FD.Fil (-n)).dualAnnihilator) =
        Module.finrank K ((FD.Fil (1 - (n + 1))).dualAnnihilator) :=
      congrArg (fun s : Submodule K (Module.Dual K D) => Module.finrank K s)
        (congrArg Submodule.dualAnnihilator (congrArg FD.Fil hn.symm))
    change Module.finrank K (FD.Fil (-n)) +
        Module.finrank K ((FD.Fil (1 - (n + 1))).dualAnnihilator) = _
    rw [← hfil]
    exact hdual_succ
  have horig_gr' : Module.finrank K (grPiece FD (-n)) +
      Module.finrank K (FD.Fil (1 - n)) = Module.finrank K (FD.Fil (-n)) := by
    have hrank : Module.finrank K (FD.Fil (-n + 1)) =
        Module.finrank K (FD.Fil (1 - n)) :=
      congrArg (fun s : Submodule K D => Module.finrank K s)
        (congrArg FD.Fil hn')
    rw [hrank] at horig_gr
    exact horig_gr
  omega


private theorem eval_smul_left
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    (c : K) (x : BdR ⊗[Qp] Module.Dual Qp V) (y : BdR ⊗[Qp] V) :
    ev (c • x) y = c • ev x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b ℓ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b' v =>
          rw [TensorProduct.smul_tmul', hev, hev]
          simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]
      | add y z hy hz => simp [map_add, hy, hz, smul_add]
  | add x z hx hz => simp [smul_add, map_add, hx, hz]

private theorem eval_smul_right
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    (c : K) (x : BdR ⊗[Qp] Module.Dual Qp V) (y : BdR ⊗[Qp] V) :
    ev x (c • y) = c • ev x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b ℓ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b' v =>
          rw [TensorProduct.smul_tmul', hev, hev]
          simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]
      | add y z hy hz => simp [smul_add, map_add, hy, hz]
  | add x z hx hz => simp [map_add, hx, hz, smul_add]

private def evalK
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b')) :
    (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[K] (BdR ⊗[Qp] V) →ₗ[K] BdR where
  toFun x :=
    { toFun := ev x
      map_add' := (ev x).map_add
      map_smul' := fun c y => eval_smul_right ev hev c x y }
  map_add' := by
    intro x y
    ext z
    simp
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    exact eval_smul_left ev hev c x y

private theorem evalK_filAmb_mem
    (FilB : ℤ → Submodule K BdR)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j,
      b * b' ∈ FilB (i + j))
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    (i j : ℤ) (x : BdR ⊗[Qp] Module.Dual Qp V) (y : BdR ⊗[Qp] V)
    (hx : x ∈ filAmb (V := Module.Dual Qp V) FilB i)
    (hy : y ∈ filAmb (V := V) FilB j) :
    ev x y ∈ FilB (i + j) := by
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (FilB (i + j))
    {x | ∃ b ∈ FilB i, ∃ ℓ : Module.Dual Qp V, x = b ⊗ₜ[Qp] ℓ}
    {y | ∃ b ∈ FilB j, ∃ v : V, y = b ⊗ₜ[Qp] v}
    (evalK ev hev)
  · rintro _ ⟨b, hb, ℓ, rfl⟩ _ ⟨b', hb', v, rfl⟩
    change ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) ∈ FilB (i + j)
    rw [hev]
    rw [← IsScalarTower.algebraMap_smul K (ℓ v) (b * b')]
    exact Submodule.smul_mem _ _ (hFilB_mul i j b hb b' hb')
  · exact hx
  · exact hy

private theorem dual_target_fil_le_map
    (A : DiagonalAction Qp K BdR G V)
    (AD : DiagonalAction Qp K BdR G (Module.Dual Qp V))
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR AD)]
    (FilB : ℤ → Submodule K BdR)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j,
      b * b' ∈ FilB (i + j))
    (hFilB_one_disjoint : ∀ c : K, algebraMap K BdR c ∈ FilB 1 → c = 0)
    (FD : FilteredVectorSpace K (D_dR A))
    (FDD : FilteredVectorSpace K (D_dR AD))
    (hFD : ∀ i : ℤ,
      FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFDD : ∀ i : ℤ,
      FDD.Fil i = (filAmb (V := Module.Dual Qp V) FilB i).comap (D_dR AD).subtype)
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    (φ : Module.Dual K (D_dR A) →ₗ[K] (D_dR AD))
    (hφ : ∀ (ℓ : Module.Dual K (D_dR A)) (d : D_dR A),
      ev (φ ℓ : BdR ⊗[Qp] Module.Dual Qp V) (d : BdR ⊗[Qp] V) =
        algebraMap K BdR (ℓ d))
    (hφsurj : Function.Surjective φ) (i : ℤ) :
    FDD.Fil i ≤ ((dualFil FD).Fil i).map φ := by
  intro x hx
  obtain ⟨ℓ, rfl⟩ := hφsurj x
  apply Submodule.mem_map.mpr
  refine ⟨ℓ, ?_, rfl⟩
  rw [dualFil, Submodule.mem_dualAnnihilator]
  intro d hd
  have hxd : (φ ℓ : BdR ⊗[Qp] Module.Dual Qp V) ∈
      filAmb (V := Module.Dual Qp V) FilB i := by
    rw [hFDD i] at hx
    exact hx
  have hdd : (d : BdR ⊗[Qp] V) ∈ filAmb (V := V) FilB (1 - i) := by
    rw [hFD (1 - i)] at hd
    exact hd
  have heval := evalK_filAmb_mem FilB hFilB_mul ev hev i (1 - i) _ _ hxd hdd
  rw [hφ, show i + (1 - i) = (1 : ℤ) by ring] at heval
  exact hFilB_one_disjoint (ℓ d) heval

private theorem dualMap_injective
    (A : DiagonalAction Qp K BdR G V)
    (AD : DiagonalAction Qp K BdR G (Module.Dual Qp V))
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR AD)]
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp]
      (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (φ : Module.Dual K (D_dR A) →ₗ[K] (D_dR AD))
    (hφ : ∀ (ℓ : Module.Dual K (D_dR A)) (d : D_dR A),
      ev (φ ℓ : BdR ⊗[Qp] Module.Dual Qp V) (d : BdR ⊗[Qp] V) =
        algebraMap K BdR (ℓ d)) : Function.Injective φ := by
  intro ℓ₁ ℓ₂ hℓ
  apply LinearMap.ext
  intro d
  apply (algebraMap K BdR).injective
  rw [← hφ, ← hφ, hℓ]

private theorem mulTensor_smul_left
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w))
    (c : K) (x : BdR ⊗[Qp] V) (y : BdR ⊗[Qp] W) :
    μ (c • x) y = c • μ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b' w =>
          rw [TensorProduct.smul_tmul', hμ, hμ]
          simp [Algebra.smul_def, TensorProduct.smul_tmul', mul_assoc]
      | add y z hy hz => simp [map_add, hy, hz, smul_add]
  | add x z hx hz => simp [smul_add, map_add, hx, hz]

private theorem mulTensor_smul_right
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w))
    (c : K) (x : BdR ⊗[Qp] V) (y : BdR ⊗[Qp] W) :
    μ x (c • y) = c • μ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b' w =>
          rw [TensorProduct.smul_tmul', hμ, hμ]
          simp [Algebra.smul_def, TensorProduct.smul_tmul', mul_assoc, mul_comm]
      | add y z hy hz => simp [smul_add, map_add, hy, hz]
  | add x z hx hz => simp [map_add, hx, hz, smul_add]

private def mulTensorK
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w)) :
    (BdR ⊗[Qp] V) →ₗ[K] (BdR ⊗[Qp] W) →ₗ[K]
      (BdR ⊗[Qp] (V ⊗[Qp] W)) where
  toFun x :=
    { toFun := μ x
      map_add' := (μ x).map_add
      map_smul' := fun c y => mulTensor_smul_right μ hμ c x y }
  map_add' := by intro x y; ext z; simp
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    exact mulTensor_smul_left μ hμ c x y

private theorem mulTensorK_filAmb_mem
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (FilB : ℤ → Submodule K BdR)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j,
      b * b' ∈ FilB (i + j))
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w))
    (i j : ℤ) (x : BdR ⊗[Qp] V) (y : BdR ⊗[Qp] W)
    (hx : x ∈ filAmb (V := V) FilB i)
    (hy : y ∈ filAmb (V := W) FilB j) :
    μ x y ∈ filAmb (V := V ⊗[Qp] W) FilB (i + j) := by
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (filAmb (V := V ⊗[Qp] W) FilB (i + j))
    {x | ∃ b ∈ FilB i, ∃ v : V, x = b ⊗ₜ[Qp] v}
    {y | ∃ b ∈ FilB j, ∃ w : W, y = b ⊗ₜ[Qp] w}
    (mulTensorK μ hμ)
  · rintro _ ⟨b, hb, v, rfl⟩ _ ⟨b', hb', w, rfl⟩
    change μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) ∈ _
    rw [hμ]
    apply Submodule.subset_span
    exact ⟨b * b', hFilB_mul i j b hb b' hb', v ⊗ₜ[Qp] w, rfl⟩
  · exact hx
  · exact hy

private theorem tensorFil_map_le
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G W)
    (AT : DiagonalAction Qp K BdR G (V ⊗[Qp] W))
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')]
    [Module.Finite K (D_dR AT)]
    (FilB : ℤ → Submodule K BdR)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j,
      b * b' ∈ FilB (i + j))
    (FD : FilteredVectorSpace K (D_dR A))
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FDT : FilteredVectorSpace K (D_dR AT))
    (hFD : ∀ i, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFD' : ∀ i, FD'.Fil i = (filAmb (V := W) FilB i).comap (D_dR A').subtype)
    (hFDT : ∀ i, FDT.Fil i =
      (filAmb (V := V ⊗[Qp] W) FilB i).comap (D_dR AT).subtype)
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w))
    (φ : ((D_dR A) ⊗[K] (D_dR A')) →ₗ[K] (D_dR AT))
    (hφ : ∀ (d : D_dR A) (d' : D_dR A'),
      (φ (d ⊗ₜ[K] d') : BdR ⊗[Qp] (V ⊗[Qp] W)) =
        μ (d : BdR ⊗[Qp] V) (d' : BdR ⊗[Qp] W))
    (n : ℤ) : ((def_6_2_2_tensor FD FD').Fil n).map φ ≤ FDT.Fil n := by
  rw [def_6_2_2_tensor]
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le ?_
  rintro ⟨⟨p, q⟩, hpq⟩
  intro x hx
  obtain ⟨z, rfl⟩ := hx
  rw [hFDT n]
  change (φ (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil q) z) :
    BdR ⊗[Qp] (V ⊗[Qp] W)) ∈ filAmb (V := V ⊗[Qp] W) FilB n
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d d' =>
      change (φ ((d : D_dR A) ⊗ₜ[K] (d' : D_dR A')) :
        BdR ⊗[Qp] (V ⊗[Qp] W)) ∈ _
      rw [hφ]
      have hd : ((d : FD.Fil p) : D_dR A) ∈
          (filAmb (V := V) FilB p).comap (D_dR A).subtype := by
        rw [← hFD p]
        exact d.property
      have hd' : ((d' : FD'.Fil q) : D_dR A') ∈
          (filAmb (V := W) FilB q).comap (D_dR A').subtype := by
        rw [← hFD' q]
        exact d'.property
      have hm := mulTensorK_filAmb_mem FilB hFilB_mul μ hμ p q
        (d : BdR ⊗[Qp] V) (d' : BdR ⊗[Qp] W) hd hd'
      simpa only [hpq] using hm
  | add z₁ z₂ hz₁ hz₂ => simpa using Submodule.add_mem _ hz₁ hz₂

private theorem tensorMap_baseChange_identity
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G W)
    (AT : DiagonalAction Qp K BdR G (V ⊗[Qp] W))
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')]
    [Module.Finite K (D_dR AT)]
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] W) →ₗ[Qp]
      (BdR ⊗[Qp] (V ⊗[Qp] W)))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (w : W),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] w) =
        (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] w))
    (φ : ((D_dR A) ⊗[K] (D_dR A')) →ₗ[K] (D_dR AT))
    (hφ : ∀ (d : D_dR A) (d' : D_dR A'),
      (φ (d ⊗ₜ[K] d') : BdR ⊗[Qp] (V ⊗[Qp] W)) =
        μ (d : BdR ⊗[Qp] V) (d' : BdR ⊗[Qp] W)) :
    alphaV AT ∘ₗ φ.baseChange BdR =
      (TensorProduct.AlgebraTensorModule.distribBaseChange Qp BdR V W).symm.toLinearMap ∘ₗ
        TensorProduct.map (alphaV A) (alphaV A') ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange K BdR
          (D_dR A) (D_dR A')).toLinearMap := by
  have hmul : ∀ (x : BdR ⊗[Qp] V) (y : BdR ⊗[Qp] W),
      μ x y =
        (TensorProduct.AlgebraTensorModule.distribBaseChange Qp BdR V W).symm
          (x ⊗ₜ[BdR] y) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c' w => simpa using hμ c v c' w
      | add y z hy hz =>
        rw [map_add, hy, hz, TensorProduct.tmul_add, map_add]
    | add x y hx hy =>
      intro z
      simp only [map_add, LinearMap.add_apply, hx z, hy z,
        TensorProduct.add_tmul]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d d' =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.map_tmul, alphaV, LinearMap.liftBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
      change (b • (φ (d ⊗ₜ[K] d') : D_dR AT) :
        BdR ⊗[Qp] (V ⊗[Qp] W)) = _
      rw [hφ]
      rw [hmul]
      rw [← LinearEquiv.map_smul]
      apply congrArg
      simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.map_tmul, LinearMap.liftBaseChange_tmul,
        TensorProduct.smul_tmul']
    | add x y hx hy =>
      simpa only [TensorProduct.tmul_add, map_add] using
        congrArg₂ (fun a b => a + b) hx hy
  | add x y hx hy =>
    simpa only [TensorProduct.add_tmul, map_add] using
      congrArg₂ (fun a b => a + b) hx hy

private lemma invariantMap_injective
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (A' : DiagonalAction Qp K BdR G W) (A : DiagonalAction Qp K BdR G V)
    (f : W →ₗ[Qp] V) (hf : Function.Injective f)
    (Df : (D_dR A') →ₗ[K] (D_dR A))
    (hDf : ∀ d : D_dR A',
      (Df d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id f (d : BdR ⊗[Qp] W)) :
    Function.Injective Df := by
  intro x y hxy
  apply Subtype.ext
  apply tensorMapK_injective (K := K) (BdR := BdR) (V := W) f hf
  change TensorProduct.map LinearMap.id f (x : BdR ⊗[Qp] W) =
    TensorProduct.map LinearMap.id f (y : BdR ⊗[Qp] W)
  rw [← hDf, ← hDf, hxy]

private lemma invariantMap_fil_le
    {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]
    (A' : DiagonalAction Qp K BdR G W) (A : DiagonalAction Qp K BdR G V)
    (FilB : ℤ → Submodule K BdR)
    [Module.Finite K (D_dR A')] [Module.Finite K (D_dR A)]
    (FD' : FilteredVectorSpace K (D_dR A')) (FD : FilteredVectorSpace K (D_dR A))
    (hFD' : ∀ i, FD'.Fil i = (filAmb (V := W) FilB i).comap (D_dR A').subtype)
    (hFD : ∀ i, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (f : W →ₗ[Qp] V) (Df : (D_dR A') →ₗ[K] (D_dR A))
    (hDf : ∀ d : D_dR A',
      (Df d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id f (d : BdR ⊗[Qp] W))
    (n : ℤ) : (FD'.Fil n).map Df ≤ FD.Fil n := by
  apply Submodule.map_le_iff_le_comap.mpr
  intro d hd
  rw [hFD n]
  rw [hFD' n] at hd
  change (Df d : BdR ⊗[Qp] V) ∈ filAmb (V := V) FilB n
  rw [hDf]
  exact filAmb_map_tensor_le (K := K) (BdR := BdR) (V := W) FilB n f
    (Submodule.mem_map_of_mem hd)

private def tensorMapKExact
    {Qp K BdR V W : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup V] [Module Qp V] [AddCommGroup W] [Module Qp W]
    (f : V →ₗ[Qp] W) : (BdR ⊗[Qp] V) →ₗ[K] (BdR ⊗[Qp] W) where
  toFun := TensorProduct.map LinearMap.id f
  map_add' := (TensorProduct.map LinearMap.id f).map_add
  map_smul' := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, hx, hy]

private theorem filAmb_tensorMap_mem
    {Qp K BdR V W : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup V] [Module Qp V] [AddCommGroup W] [Module Qp W]
    (FilB : ℤ → Submodule K BdR) (n : ℤ) (f : V →ₗ[Qp] W)
    {x : BdR ⊗[Qp] V} (hx : x ∈ filAmb (Qp := Qp) (V := V) FilB n) :
    tensorMapKExact (K := K) (BdR := BdR) f x ∈ filAmb (Qp := Qp) (V := W) FilB n := by
  unfold filAmb at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, v, rfl⟩ := hx
      exact Submodule.subset_span ⟨b, hb, f v, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

private theorem tensorMapKExact_comp
    {Qp K BdR U V W : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup U] [Module Qp U] [AddCommGroup V] [Module Qp V]
    [AddCommGroup W] [Module Qp W]
    (f : U →ₗ[Qp] V) (g : V →ₗ[Qp] W) :
    (tensorMapKExact (K := K) (BdR := BdR) g).comp (tensorMapKExact f) =
      tensorMapKExact (g.comp f) := by
  ext b u
  rfl

private theorem tensorMapKExact_id
    {Qp K BdR V : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup V] [Module Qp V] :
    tensorMapKExact (K := K) (BdR := BdR) (LinearMap.id : V →ₗ[Qp] V) = LinearMap.id := by
  ext b v
  rfl

private theorem tensorMapKExact_injective
    {Qp K BdR V W : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup V] [Module Qp V] [AddCommGroup W] [Module Qp W]
    (f : V →ₗ[Qp] W) (hf : Function.Injective f) :
    Function.Injective (tensorMapKExact (K := K) (BdR := BdR) f) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

private theorem tensorMapKExact_surjective
    {Qp K BdR V W : Type*} [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [AddCommGroup V] [Module Qp V] [AddCommGroup W] [Module Qp W]
    (f : V →ₗ[Qp] W) (hf : Function.Surjective f) :
    Function.Surjective (tensorMapKExact (K := K) (BdR := BdR) f) := by
  exact LinearMap.lTensor_surjective BdR hf

private theorem filteredSES_of_kernel_and_finrank
    {F D' D D'' : Type*} [Field F]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D''] [Module F D''] [Module.Finite F D'']
    (FD' : FilteredVectorSpace F D') (FD : FilteredVectorSpace F D)
    (FD'' : FilteredVectorSpace F D'')
    (i : D' →ₗ[F] D) (p : D →ₗ[F] D'')
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : LinearMap.range i = LinearMap.ker p)
    (hker_fil : ∀ n, LinearMap.range i ⊓ FD.Fil n = (FD'.Fil n).map i)
    (hfil_p : ∀ n, (FD.Fil n).map p ≤ FD''.Fil n)
    (hfil_rank : ∀ n,
      Module.finrank F (FD.Fil n) =
        Module.finrank F (FD'.Fil n) + Module.finrank F (FD''.Fil n)) :
    IsFilteredSES FD' FD FD'' i p := by
  refine ⟨hi, hp, hker, ?_⟩
  intro n
  constructor
  · exact (hker_fil n).symm
  · apply Submodule.eq_of_le_of_finrank_eq (hfil_p n)
    have hrestricted : (LinearMap.ker (p.domRestrict (FD.Fil n))) ≃ₗ[F]
        ↥((LinearMap.range i : Submodule F D) ⊓ FD.Fil n) := by
      rw [hker]
      rw [LinearMap.ker_domRestrict]
      have he := Submodule.comapSubtypeEquivOfLe
        (inf_le_right : LinearMap.ker p ⊓ FD.Fil n ≤ FD.Fil n)
      apply LinearEquiv.trans (LinearEquiv.ofEq _ _ ?_) he
      ext x
      simp
    have hmaprank : Module.finrank F ((FD.Fil n).map p) =
        Module.finrank F (FD.Fil n) -
          Module.finrank F ↥((LinearMap.range i : Submodule F D) ⊓ FD.Fil n) := by
      rw [← LinearMap.range_domRestrict]
      have hnull := (p.domRestrict (FD.Fil n)).finrank_range_add_finrank_ker
      rw [LinearEquiv.finrank_eq hrestricted] at hnull
      omega
    have hirank : Module.finrank F ((FD'.Fil n).map i) = Module.finrank F (FD'.Fil n) := by
      rw [← LinearMap.range_domRestrict]
      exact LinearMap.finrank_range_of_inj (hi.comp Subtype.val_injective)
    rw [hmaprank, hker_fil n, hirank, hfil_rank n]
    omega

theorem endpoint_finranks_of_add
    {F E' E E'' X' X X'' : Type*} [Field F]
    [AddCommGroup E'] [Module F E'] [Module.Finite F E']
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    [AddCommGroup E''] [Module F E''] [Module.Finite F E'']
    [AddCommGroup X'] [Module F X'] [Module.Finite F X']
    [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup X''] [Module F X''] [Module.Finite F X'']
    (hE : Module.finrank F E = Module.finrank F E' + Module.finrank F E'')
    (hX : Module.finrank F X = Module.finrank F X' + Module.finrank F X'')
    (hmiddle : Module.finrank F E = Module.finrank F X)
    (hle' : Module.finrank F E' ≤ Module.finrank F X')
    (hle'' : Module.finrank F E'' ≤ Module.finrank F X'') :
    Module.finrank F E' = Module.finrank F X' ∧
      Module.finrank F E'' = Module.finrank F X'' := by
  omega

theorem endpoint_dimensions_of_add
    (d d' d'' v v' v'' : ℕ)
    (hd : d = d' + d'') (hv : v = v' + v'') (hmiddle : d = v)
    (hle' : d' ≤ v') (hle'' : d'' ≤ v'') :
    d' = v' ∧ d'' = v'' := by
  omega

theorem filtered_total_finrank_add
    {F D' D D'' : Type*} [Field F]
    [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup D''] [Module F D''] [Module.Finite F D'']
    (FD' : FilteredVectorSpace F D') (FD : FilteredVectorSpace F D)
    (FD'' : FilteredVectorSpace F D'')
    (hfil_rank : ∀ n,
      Module.finrank F (FD.Fil n) =
        Module.finrank F (FD'.Fil n) + Module.finrank F (FD''.Fil n)) :
    Module.finrank F D = Module.finrank F D' + Module.finrank F D'' := by
  obtain ⟨a', ha'⟩ := FD'.exhaustive
  obtain ⟨a, ha⟩ := FD.exhaustive
  obtain ⟨a'', ha''⟩ := FD''.exhaustive
  let n := min a' (min a a'')
  have hn' : n ≤ a' := min_le_left _ _
  have hn : n ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hn'' : n ≤ a'' := le_trans (min_le_right _ _) (min_le_right _ _)
  have h := hfil_rank n
  rw [ha' n hn', ha n hn, ha'' n hn'',
    finrank_top, finrank_top, finrank_top] at h
  exact h

theorem invariant_maps_exact
    {Qp K BdR G V V' V'' : Type*}
    [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [Group G]
    [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]
    [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    [AddCommGroup V''] [Module Qp V''] [Module.Finite Qp V'']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (A'' : DiagonalAction Qp K BdR G V'')
    (hB' : A'.actB = A.actB) (hB'' : A''.actB = A.actB)
    (iV : V' →ₗ[Qp] V) (pV : V →ₗ[Qp] V'')
    (hi : Function.Injective iV) (hp : Function.Surjective pV)
    (hexact : LinearMap.range iV = LinearMap.ker pV)
    (hiV_equiv : ∀ (g : G) (v' : V'), iV (A'.ρ g v') = A.ρ g (iV v'))
    (hpV_equiv : ∀ (g : G) (v : V), pV (A.ρ g v) = A''.ρ g (pV v))
    (Di : (D_dR A') →ₗ[K] (D_dR A))
    (Dp : (D_dR A) →ₗ[K] (D_dR A''))
    (hDi : ∀ d : D_dR A',
      (Di d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V'))
    (hDp : ∀ d : D_dR A,
      (Dp d : BdR ⊗[Qp] V'') = TensorProduct.map LinearMap.id pV (d : BdR ⊗[Qp] V)) :
    Function.Injective Di ∧ LinearMap.range Di = LinearMap.ker Dp := by
  have hti : Function.Injective
      (tensorMapKExact (K := K) (BdR := BdR) iV) :=
    tensorMapKExact_injective iV hi
  have hDi_inj : Function.Injective Di := by
    intro x y hxy
    apply Subtype.ext
    apply hti
    change TensorProduct.map LinearMap.id iV (x : BdR ⊗[Qp] V') =
      TensorProduct.map LinearMap.id iV (y : BdR ⊗[Qp] V')
    rw [← hDi, ← hDi, hxy]
  refine ⟨hDi_inj, le_antisymm ?_ ?_⟩
  · rintro _ ⟨d, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [hDp, hDi]
    change tensorMapKExact (K := K) (BdR := BdR) pV
      (tensorMapKExact iV (d : BdR ⊗[Qp] V')) = 0
    change ((tensorMapKExact (K := K) (BdR := BdR) pV).comp
      (tensorMapKExact iV)) (d : BdR ⊗[Qp] V') = 0
    rw [tensorMapKExact_comp]
    have hcomp : pV.comp iV = 0 := by
      ext v
      have : iV v ∈ LinearMap.ker pV := hexact ▸ LinearMap.mem_range_self iV v
      exact this
    rw [hcomp]
    induction (d : BdR ⊗[Qp] V') using TensorProduct.induction_on with
    | zero => rfl
    | tmul b v =>
        change b ⊗ₜ[Qp] (0 : V' →ₗ[Qp] V'') v = 0
        simp
    | add x y hx hy => simpa only [map_add, add_zero] using congrArg₂ (.+.) hx hy
  · intro d hd
    have hd0 : tensorMapKExact (K := K) (BdR := BdR) pV
        (d : BdR ⊗[Qp] V) = 0 := by
      change TensorProduct.map LinearMap.id pV (d : BdR ⊗[Qp] V) = 0
      rw [← hDp]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hd)
    have hlinexact : Function.Exact iV pV :=
      LinearMap.exact_iff.mpr hexact.symm
    have htexact := lTensor_exact BdR hlinexact hp
    have hxker : (d : BdR ⊗[Qp] V) ∈
        LinearMap.ker (LinearMap.lTensor BdR pV) := by
      exact hd0
    rw [LinearMap.exact_iff] at htexact
    have hxrange : (d : BdR ⊗[Qp] V) ∈
        LinearMap.range (LinearMap.lTensor BdR iV) := by
      rw [← htexact]
      exact hxker
    obtain ⟨y, hy⟩ := hxrange
    have hy' : tensorMapKExact (K := K) (BdR := BdR) iV y =
        (d : BdR ⊗[Qp] V) := by
      change TensorProduct.map LinearMap.id iV y = (d : BdR ⊗[Qp] V)
      exact hy
    have hintertwine (g : G) (z : BdR ⊗[Qp] V') :
        tensorMapKExact (K := K) (BdR := BdR) iV (A'.act g z) =
          A.act g (tensorMapKExact (K := K) (BdR := BdR) iV z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b v =>
          simp only [DiagonalAction.act_tmul]
          change A'.actB g b ⊗ₜ[Qp] iV (A'.ρ g v) =
            A.actB g b ⊗ₜ[Qp] A.ρ g (iV v)
          rw [hB', hiV_equiv]
      | add x y hx hy => simpa only [map_add] using congrArg₂ (.+.) hx hy
    have hyfixed : ∀ g : G, A'.act g y = y := by
      intro g
      apply hti
      rw [hintertwine, hy']
      rw [d.property g]
    let d' : D_dR A' := ⟨y, hyfixed⟩
    refine ⟨d', ?_⟩
    apply Subtype.ext
    rw [hDi]
    exact hy'

theorem invariant_map_filtered_kernel
    {Qp K BdR G V V' : Type*}
    [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [Group G]
    [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]
    [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')]
    (FilB : ℤ → Submodule K BdR)
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FD : FilteredVectorSpace K (D_dR A))
    (hFD' : ∀ i, FD'.Fil i =
      (filAmb (Qp := Qp) (V := V') FilB i).comap (D_dR A').subtype)
    (hFD : ∀ i, FD.Fil i =
      (filAmb (Qp := Qp) (V := V) FilB i).comap (D_dR A).subtype)
    (iV : V' →ₗ[Qp] V) (hi : Function.Injective iV)
    (Di : (D_dR A') →ₗ[K] (D_dR A))
    (hDi : ∀ d : D_dR A',
      (Di d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V')) :
    ∀ n, LinearMap.range Di ⊓ FD.Fil n = (FD'.Fil n).map Di := by
  obtain ⟨r, hr⟩ := iV.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  intro n
  apply le_antisymm
  · rintro x ⟨⟨d, rfl⟩, hd⟩
    refine ⟨d, ?_, rfl⟩
    rw [hFD' n]
    rw [hFD n] at hd
    have himage : tensorMapKExact (K := K) (BdR := BdR) iV
        (d : BdR ⊗[Qp] V') ∈ filAmb (Qp := Qp) (V := V) FilB n := by
      change TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V') ∈ _
      rw [← hDi]
      exact hd
    have hback := filAmb_tensorMap_mem (K := K) (BdR := BdR)
      FilB n r himage
    change tensorMapKExact (K := K) (BdR := BdR) r
      (tensorMapKExact iV (d : BdR ⊗[Qp] V')) ∈ _ at hback
    change ((tensorMapKExact (K := K) (BdR := BdR) r).comp
      (tensorMapKExact iV)) (d : BdR ⊗[Qp] V') ∈ _ at hback
    rw [tensorMapKExact_comp, hr, tensorMapKExact_id] at hback
    exact hback
  · rintro x ⟨d, hd, rfl⟩
    constructor
    · exact LinearMap.mem_range_self Di d
    · rw [hFD n]
      rw [hFD' n] at hd
      change (Di d : BdR ⊗[Qp] V) ∈ filAmb (Qp := Qp) (V := V) FilB n
      rw [hDi]
      exact filAmb_tensorMap_mem (K := K) (BdR := BdR) FilB n iV hd

theorem invariant_filteredSES
    {Qp K BdR G V V' V'' : Type*}
    [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [Group G]
    [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]
    [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    [AddCommGroup V''] [Module Qp V''] [Module.Finite Qp V'']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (A'' : DiagonalAction Qp K BdR G V'')
    (hB' : A'.actB = A.actB) (hB'' : A''.actB = A.actB)
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')]
    [Module.Finite K (D_dR A'')]
    (FilB : ℤ → Submodule K BdR)
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FD : FilteredVectorSpace K (D_dR A))
    (FD'' : FilteredVectorSpace K (D_dR A''))
    (hFD' : ∀ i, FD'.Fil i =
      (filAmb (Qp := Qp) (V := V') FilB i).comap (D_dR A').subtype)
    (hFD : ∀ i, FD.Fil i =
      (filAmb (Qp := Qp) (V := V) FilB i).comap (D_dR A).subtype)
    (hFD'' : ∀ i, FD''.Fil i =
      (filAmb (Qp := Qp) (V := V'') FilB i).comap (D_dR A'').subtype)
    (iV : V' →ₗ[Qp] V) (pV : V →ₗ[Qp] V'')
    (hi : Function.Injective iV) (hp : Function.Surjective pV)
    (hexact : LinearMap.range iV = LinearMap.ker pV)
    (hiV_equiv : ∀ (g : G) (v' : V'), iV (A'.ρ g v') = A.ρ g (iV v'))
    (hpV_equiv : ∀ (g : G) (v : V), pV (A.ρ g v) = A''.ρ g (pV v))
    (Di : (D_dR A') →ₗ[K] (D_dR A))
    (Dp : (D_dR A) →ₗ[K] (D_dR A''))
    (hDi : ∀ d : D_dR A',
      (Di d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V'))
    (hDp : ∀ d : D_dR A,
      (Dp d : BdR ⊗[Qp] V'') = TensorProduct.map LinearMap.id pV (d : BdR ⊗[Qp] V))
    (hgr_add : ∀ n : ℤ,
      Module.finrank K (FD.Fil n) =
        Module.finrank K (FD'.Fil n) + Module.finrank K (FD''.Fil n)) :
    IsFilteredSES FD' FD FD'' Di Dp := by
  obtain ⟨hDi_inj, hker⟩ := invariant_maps_exact A A' A'' hB' hB''
    iV pV hi hp hexact hiV_equiv hpV_equiv Di Dp hDi hDp
  have htotal := filtered_total_finrank_add FD' FD FD'' hgr_add
  have hDp_surj : Function.Surjective Dp := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hnull := Dp.finrank_range_add_finrank_ker
    rw [← hker, LinearMap.finrank_range_of_inj hDi_inj] at hnull
    omega
  have hker_fil := invariant_map_filtered_kernel A A' FilB FD' FD hFD' hFD
    iV hi Di hDi
  have hfil_p (n : ℤ) : (FD.Fil n).map Dp ≤ FD''.Fil n := by
    rintro _ ⟨d, hd, rfl⟩
    rw [hFD'' n]
    rw [hFD n] at hd
    change (Dp d : BdR ⊗[Qp] V'') ∈ filAmb (Qp := Qp) (V := V'') FilB n
    rw [hDp]
    exact filAmb_tensorMap_mem (K := K) (BdR := BdR) FilB n pV hd
  exact filteredSES_of_kernel_and_finrank FD' FD FD'' Di Dp
    hDi_inj hDp_surj hker hker_fil hfil_p hgr_add

theorem invariant_endpoint_dimensions
    {Qp K BdR G V V' V'' : Type*}
    [Field Qp] [Field K] [Algebra Qp K]
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [Group G]
    [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]
    [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    [AddCommGroup V''] [Module Qp V''] [Module.Finite Qp V'']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (A'' : DiagonalAction Qp K BdR G V'')
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')]
    [Module.Finite K (D_dR A'')]
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FD : FilteredVectorSpace K (D_dR A))
    (FD'' : FilteredVectorSpace K (D_dR A''))
    (iV : V' →ₗ[Qp] V) (pV : V →ₗ[Qp] V'')
    (hi : Function.Injective iV) (hp : Function.Surjective pV)
    (hexact : LinearMap.range iV = LinearMap.ker pV)
    (hadm : IsDeRham A)
    (hle' : Module.finrank K (D_dR A') ≤ Module.finrank Qp V')
    (hle'' : Module.finrank K (D_dR A'') ≤ Module.finrank Qp V'')
    (hgr_add : ∀ n : ℤ,
      Module.finrank K (FD.Fil n) =
        Module.finrank K (FD'.Fil n) + Module.finrank K (FD''.Fil n)) :
    Module.finrank K (D_dR A') = Module.finrank Qp V' ∧
      Module.finrank K (D_dR A'') = Module.finrank Qp V'' := by
  have hdimD := filtered_total_finrank_add FD' FD FD'' hgr_add
  have hdimA : Module.finrank K (D_dR A) = Module.finrank Qp V := by
    have h := (LinearEquiv.ofBijective (alphaV A) hadm).finrank_eq
    simpa only [Module.finrank_baseChange] using h
  have hdimV : Module.finrank Qp V =
      Module.finrank Qp V' + Module.finrank Qp V'' := by
    have hnull := pV.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp, ← hexact,
      finrank_top, LinearMap.finrank_range_of_inj hi] at hnull
    omega
  exact endpoint_dimensions_of_add _ _ _ _ _ _ hdimD hdimV hdimA hle' hle''

/-- [prop:6.3.3] The faithful functor `D_dR : Rep^{dR}_{ℚ_p}(G_K) → Fil_K` carries short
exact sequences to short exact sequences: for de Rham `V` and a `G`-equivariant short
exact sequence `0 → V' → V → V'' → 0` in `Rep_{ℚ_p}(G_K)`, the induced sequence
`0 → D_dR(V') → D_dR(V) → D_dR(V'') → 0` is short exact in `Fil_K` (`D_dR(V')` gets the
subspace filtration, `D_dR(V'')` the quotient filtration; equation (6.2.1)).

Everything is pinned: the three diagonal actions share the same period-ring action
(`hB'`, `hB''`); `iV`, `pV` form a genuine SES of `ℚ_p`-spaces and are `G`-equivariant
through the carried representations (`hiV_equiv`, `hpV_equiv`); the maps `Di`, `Dp` on
invariants are pinned to `id_{B_dR} ⊗ iV`, `id_{B_dR} ⊗ pV` through the injective
inclusions `D_dR(·) ↪ B_dR ⊗ (·)` (`hDi`, `hDp`); and **all three filtrations are
pinned to the ambient `t`-adic one**: `FilB` is a decreasing `G`-stable filtration on
`B_dR`, and `Fil^i(D_dR(·)) = D_dR(·) ∩ (Fil^i(B_dR) ⊗ ·)` (`hFD'`, `hFD`, `hFD''`),
the canonical filtration of §6.3.

Deviation note: the abstract `(BdR, FilB)` package does not know `gr(B_dR) = B_HT`
or Tate–Sen, which the book's proof uses (via `D_HT`-exactness, Prop 6.3.2). That
Hodge–Tate input is therefore *hypothesized* as the per-degree `Fil`-dimension
additivity `hgr_add`; the conclusions are the book's: `V'` and `V''` are de Rham
(Theorem 5.2.1(2)) and the sequence of `D_dR`'s is short exact in `Fil_K`. -/
theorem prop_6_3_3
    {V' V'' : Type*} [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    [AddCommGroup V''] [Module Qp V''] [Module.Finite Qp V'']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (A'' : DiagonalAction Qp K BdR G V'')
    (hB' : A'.actB = A.actB) (hB'' : A''.actB = A.actB)
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')] [Module.Finite K (D_dR A'')]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing and `G`-stable:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    -- the filtered structures on the three `D_dR`'s, pinned to the ambient filtration:
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FD : FilteredVectorSpace K (D_dR A))
    (FD'' : FilteredVectorSpace K (D_dR A''))
    (hFD' : ∀ i : ℤ, FD'.Fil i = (filAmb (V := V') FilB i).comap (D_dR A').subtype)
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFD'' : ∀ i : ℤ, FD''.Fil i = (filAmb (V := V'') FilB i).comap (D_dR A'').subtype)
    -- the `G`-equivariant SES of `ℚ_p[G]`-modules:
    (iV : V' →ₗ[Qp] V) (pV : V →ₗ[Qp] V'')
    (hi : Function.Injective iV) (hp : Function.Surjective pV)
    (hexact : LinearMap.range iV = LinearMap.ker pV)
    (hiV_equiv : ∀ (g : G) (v' : V'), iV (A'.ρ g v') = A.ρ g (iV v'))
    (hpV_equiv : ∀ (g : G) (v : V), pV (A.ρ g v) = A''.ρ g (pV v))
    (hadm : IsDeRham A)
    -- the induced `K`-linear maps on `D_dR`, pinned to `id ⊗ iV` / `id ⊗ pV` through
    -- the injective representatives `D_dR(·) ↪ B_dR ⊗ (·)`:
    (Di : (D_dR A') →ₗ[K] (D_dR A))
    (Dp : (D_dR A) →ₗ[K] (D_dR A''))
    (hDi : ∀ d : D_dR A',
      (Di d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V'))
    (hDp : ∀ d : D_dR A,
      (Dp d : BdR ⊗[Qp] V'') = TensorProduct.map LinearMap.id pV (d : BdR ⊗[Qp] V))
    -- Hodge–Tate input, *hypothesized*: the book derives the surjectivity of
    -- `Fil^n(D_dR(V)) → Fil^n(D_dR(V''))` from exactness of `D_HT` on the (Hodge–Tate)
    -- de Rham terms, i.e. from `gr(B_dR) = B_HT` and Tate–Sen — facts about the genuine
    -- `B_dR` not derivable from the abstract `(BdR, FilB)` package. We carry its
    -- numerical output: per-degree dimension additivity of the pinned `Fil`-pieces:
    (hgr_add : ∀ n : ℤ,
      Module.finrank K (FD.Fil n) =
        Module.finrank K (FD'.Fil n) + Module.finrank K (FD''.Fil n)) :
    IsDeRham A' ∧ IsDeRham A'' ∧ IsFilteredSES FD' FD FD'' Di Dp := by
  have hFixed' : ∀ b : BdR, (∀ g : G, A'.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b := by
    simpa only [hB'] using hFixed
  have hFixed'' : ∀ b : BdR, (∀ g : G, A''.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b := by
    simpa only [hB''] using hFixed
  have hle' := finrank_invariants_le A' hFixed'
  have hle'' := finrank_invariants_le A'' hFixed''
  obtain ⟨hdim', hdim''⟩ := invariant_endpoint_dimensions A A' A''
    FD' FD FD'' iV pV hi hp hexact hadm hle' hle'' hgr_add
  exact ⟨isDeRham_of_finrank_eq A' hFixed' hdim',
    isDeRham_of_finrank_eq A'' hFixed'' hdim'',
    invariant_filteredSES A A' A'' hB' hB'' FilB FD' FD FD'' hFD' hFD hFD''
      iV pV hi hp hexact hiV_equiv hpV_equiv Di Dp hDi hDp hgr_add⟩

set_option maxHeartbeats 1000000 in
/-- [prop:6.3.3-tensor] `D_dR` is compatible with tensor products: for de Rham `V`, `V'`,
the representation `V ⊗_{ℚ_p} V'` is de Rham and the canonical `K`-linear map
`D_dR(V) ⊗_K D_dR(V') → D_dR(V ⊗_{ℚ_p} V')` is an isomorphism in `Fil_K` (tensor-product
filtration on the left, canonical filtration on the right).

Everything is pinned: the three diagonal actions share the same period-ring action and
`AT.ρ` is the diagonal action on pure tensors (`hTρ`); the canonical map `φ` is pinned on
pure tensors through the multiplication-induced pairing
`μ : (B_dR ⊗ V) → (B_dR ⊗ V') → B_dR ⊗ (V ⊗ V')`, `(b ⊗ v, b' ⊗ v') ↦ bb' ⊗ (v ⊗ v')`
(`hμ`, `hφ`); the filtrations `FD`, `FD'`, `FDT` are pinned to the ambient `t`-adic one
(`hFD`, `hFD'`, `hFDT`), with `FilB` decreasing, `G`-stable and multiplicative. The
conclusions — `V ⊗ V'` de Rham, `φ` bijective, and `φ` carrying the tensor-product
filtration onto the canonical one — are the book's claims.

Deviation note: the Hodge–Tate graded comparison the book invokes (Theorem 2.4.11 via
`gr(D_dR) = D_HT`) is not available abstractly, so its dimension output is
*hypothesized* as `hgr_tensor`. -/
theorem prop_6_3_3_tensor
    {V' : Type*} [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (AT : DiagonalAction Qp K BdR G (V ⊗[Qp] V'))
    (hB' : A'.actB = A.actB) (hTB : AT.actB = A.actB)
    (hTρ : ∀ (g : G) (v : V) (v' : V'),
      AT.ρ g (v ⊗ₜ[Qp] v') = A.ρ g v ⊗ₜ[Qp] A'.ρ g v')
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')] [Module.Finite K (D_dR AT)]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing, `G`-stable, multiplicative:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j, b * b' ∈ FilB (i + j))
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    (FD : FilteredVectorSpace K (D_dR A))
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FDT : FilteredVectorSpace K (D_dR AT))
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFD' : ∀ i : ℤ, FD'.Fil i = (filAmb (V := V') FilB i).comap (D_dR A').subtype)
    (hFDT : ∀ i : ℤ,
      FDT.Fil i = (filAmb (V := V ⊗[Qp] V') FilB i).comap (D_dR AT).subtype)
    -- the multiplication-induced pairing, pinned on pure tensors:
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] V') →ₗ[Qp] (BdR ⊗[Qp] (V ⊗[Qp] V')))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (v' : V'),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] v') = (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] v'))
    (hadm : IsDeRham A) (hadm' : IsDeRham A')
    -- the canonical map on invariants, pinned through `μ`:
    (φ : ((D_dR A) ⊗[K] (D_dR A')) →ₗ[K] (D_dR AT))
    (hφ : ∀ (d : D_dR A) (d' : D_dR A'),
      (φ (d ⊗ₜ[K] d') : BdR ⊗[Qp] (V ⊗[Qp] V'))
        = μ (d : BdR ⊗[Qp] V) (d' : BdR ⊗[Qp] V'))
    -- Hodge–Tate graded input, *hypothesized*: the book identifies `gr(D_dR) = D_HT`
    -- (Prop 6.3.2) and invokes the Hodge–Tate tensor comparison isomorphism in
    -- `Gr_{K,f}` (Theorem 2.4.11) — `gr(B_dR) = B_HT`/Tate–Sen facts not derivable
    -- from the abstract package. We carry its numerical output: the graded pieces of
    -- the canonical filtration on `D_dR(V ⊗ V')` have the convolution dimensions:
    (hgr_tensor : ∀ n : ℤ,
      Module.finrank K (grPiece FDT n)
        = ∑ᶠ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
            Module.finrank K (grPiece FD pq.1.1) *
              Module.finrank K (grPiece FD' pq.1.2)) :
    IsDeRham AT ∧ Function.Bijective φ ∧
    ∀ i : ℤ, ((def_6_2_2_tensor FD FD').Fil i).map φ = FDT.Fil i := by
  have hbase := tensorMap_baseChange_identity A A' AT μ hμ φ hφ
  have hdistK : Function.Bijective
      (TensorProduct.AlgebraTensorModule.distribBaseChange K BdR
        (D_dR A) (D_dR A')).toLinearMap :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange K BdR
      (D_dR A) (D_dR A')).bijective
  have hmap : Function.Bijective (TensorProduct.map (alphaV A) (alphaV A')) :=
    TensorProduct.map_bijective hadm hadm'
  have hdistQ : Function.Bijective
      (TensorProduct.AlgebraTensorModule.distribBaseChange Qp BdR V V').symm.toLinearMap :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange Qp BdR V V').symm.bijective
  have hright : Function.Bijective
      ((TensorProduct.AlgebraTensorModule.distribBaseChange Qp BdR V V').symm.toLinearMap ∘ₗ
        TensorProduct.map (alphaV A) (alphaV A') ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange K BdR
          (D_dR A) (D_dR A')).toLinearMap) := by
    exact hdistQ.comp (hmap.comp hdistK)
  have hcomp : Function.Bijective (alphaV AT ∘ₗ φ.baseChange BdR) := by
    rw [hbase]
    exact hright
  have hφbase_inj : Function.Injective (φ.baseChange BdR) :=
    Function.Injective.of_comp hcomp.1
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have ht : (φ.baseChange BdR) (1 ⊗ₜ[K] x) =
        (φ.baseChange BdR) (1 ⊗ₜ[K] y) := by
      simp only [LinearMap.baseChange_tmul, hxy]
    have htmul : (1 : BdR) ⊗ₜ[K] x = 1 ⊗ₜ[K] y := hφbase_inj ht
    exact Module.FaithfullyFlat.tensorProduct_mk_injective
      ((D_dR A) ⊗[K] (D_dR A')) htmul
  have hdimSource : Module.finrank K ((D_dR A) ⊗[K] (D_dR A')) =
      Module.finrank Qp (V ⊗[Qp] V') := by
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    have hA := (LinearEquiv.ofBijective (alphaV A) hadm).finrank_eq
    have hA' := (LinearEquiv.ofBijective (alphaV A') hadm').finrank_eq
    simpa only [Module.finrank_baseChange] using congrArg₂ (· * ·) hA hA'
  have hFixedT : ∀ b : BdR, (∀ g : G, AT.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b := by
    intro b hb
    apply hFixed b
    intro g
    rw [← hTB]
    exact hb g
  have hdimTarget_le : Module.finrank K (D_dR AT) ≤
      Module.finrank Qp (V ⊗[Qp] V') :=
    finrank_invariants_le AT hFixedT
  have hdimSource_le : Module.finrank K ((D_dR A) ⊗[K] (D_dR A')) ≤
      Module.finrank K (D_dR AT) :=
    LinearMap.finrank_le_finrank_of_injective hφinj
  have hdimTarget : Module.finrank K (D_dR AT) =
      Module.finrank Qp (V ⊗[Qp] V') := by omega
  have hadmT : IsDeRham AT := isDeRham_of_finrank_eq AT hFixedT hdimTarget
  have hdimφ : Module.finrank K ((D_dR A) ⊗[K] (D_dR A')) =
      Module.finrank K (D_dR AT) := hdimSource.trans hdimTarget.symm
  have hb : Function.Injective φ ↔ Function.Surjective φ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := ((D_dR A) ⊗[K] (D_dR A'))) (V₂ := D_dR AT) (f := φ) hdimφ
  have hφsurj : Function.Surjective φ := hb.mp hφinj
  refine ⟨hadmT, ⟨hφinj, hφsurj⟩, ?_⟩
  intro i
  have hA : AdaptedBasis K (D_dR A) FD := Classical.choice FD.nonempty_adaptedBasis
  have hA' : AdaptedBasis K (D_dR A') FD' := Classical.choice FD'.nonempty_adaptedBasis
  have hle := tensorFil_map_le A A' AT FilB hFilB_mul FD FD' FDT
    hFD hFD' hFDT μ hμ φ hφ i
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hfilRank : Module.finrank K ((def_6_2_2_tensor FD FD').Fil i) =
      Module.finrank K (FDT.Fil i) :=
    fil_finrank_eq_of_gr_finrank_eq (def_6_2_2_tensor FD FD') FDT
      (fun n => (hA.tensor_gr_finrank_fiber hA' n).trans (hgr_tensor n).symm) i
  have hmapRank : Module.finrank K (((def_6_2_2_tensor FD FD').Fil i).map φ) =
      Module.finrank K ((def_6_2_2_tensor FD FD').Fil i) := by
    have hrange : LinearMap.range
        (φ.domRestrict ((def_6_2_2_tensor FD FD').Fil i)) =
        ((def_6_2_2_tensor FD FD').Fil i).map φ := by
      ext x
      simp
    rw [← hrange, LinearMap.finrank_range_of_inj]
    intro x y hxy
    exact Subtype.ext (hφinj hxy)
  rw [hmapRank]
  exact hfilRank


set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- [prop:6.3.3-dual] `D_dR` is compatible with duals: for de Rham `V`, the dual `V^∨` is
de Rham and the canonical `K`-linear map `D_dR(V)^∨ → D_dR(V^∨)` is an isomorphism in
`Fil_K` (dual filtration on the left, canonical filtration on the right).

Everything is pinned: the action `AD` on `B_dR ⊗ V^∨` shares the period-ring action
(`hDB`) and is pinned as the *dual* action through the `B_dR`-valued evaluation pairing
`ev` (`hev` pins `ev` on pure tensors as `(b ⊗ ℓ, b' ⊗ v) ↦ ℓ(v)·bb'`; `hAD` is the
semilinear compatibility `ev(g·x, g·y) = g(ev(x,y))`, which forces `AD.ρ` to be the
contragredient of `A.ρ`); the comparison map `φ` is pinned through the induced perfect
pairing `D_dR(V^∨) × D_dR(V) → K` (`hφ`); the filtrations `FD`, `FDD` are pinned to the
ambient `t`-adic one (`hFD`, `hFDD`).

Deviation note: the Hodge–Tate duality comparison the book invokes is not available
abstractly, so its dimension output is *hypothesized* as `hgr_dual`. -/
theorem prop_6_3_3_dual
    (A : DiagonalAction Qp K BdR G V)
    (AD : DiagonalAction Qp K BdR G (Module.Dual Qp V))
    (hDB : AD.actB = A.actB)
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR AD)]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing and `G`-stable:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j, b * b' ∈ FilB (i + j))
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    (hFilB_one_disjoint : ∀ c : K, algebraMap K BdR c ∈ FilB 1 → c = 0)
    (FD : FilteredVectorSpace K (D_dR A))
    (FDD : FilteredVectorSpace K (D_dR AD))
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFDD : ∀ i : ℤ,
      FDD.Fil i = (filAmb (V := Module.Dual Qp V) FilB i).comap (D_dR AD).subtype)
    -- the `B_dR`-valued evaluation pairing, pinned on pure tensors:
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp] (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    -- `AD` is pinned as the dual action: the pairing is `G`-semilinear:
    (hAD : ∀ (g : G) (x : BdR ⊗[Qp] Module.Dual Qp V) (y : BdR ⊗[Qp] V),
      ev (AD.act g x) (A.act g y) = A.actB g (ev x y))
    (hadm : IsDeRham A)
    -- the comparison map, pinned through the `K`-valued duality pairing on invariants:
    (φ : Module.Dual K (D_dR A) →ₗ[K] (D_dR AD))
    (hφ : ∀ (ℓ : Module.Dual K (D_dR A)) (d : D_dR A),
      ev (φ ℓ : BdR ⊗[Qp] Module.Dual Qp V) (d : BdR ⊗[Qp] V) = algebraMap K BdR (ℓ d))
    -- Hodge–Tate graded input, *hypothesized*: the book invokes the Hodge–Tate duality
    -- comparison in `Gr_{K,f}` (Theorem 2.4.11 via `gr(D_dR) = D_HT`), not derivable
    -- abstractly. Numerical output: graded-dual dimension pinning, with the sign
    -- matching `dualFil`'s `1 - i` shift (`dim gr^n(D^∨) = dim gr^{-n}(D)`):
    (hgr_dual : ∀ n : ℤ,
      Module.finrank K (grPiece FDD n) = Module.finrank K (grPiece FD (-n))) :
    IsDeRham AD ∧ Function.Bijective φ ∧
    ∀ i : ℤ, ((dualFil FD).Fil i).map φ = FDD.Fil i := by
  have hdimA : Module.finrank K (D_dR A) = Module.finrank Qp V := by
    have h := (LinearEquiv.ofBijective (alphaV A) hadm).finrank_eq
    simpa only [Module.finrank_baseChange] using h
  have hdimD : Module.finrank K (D_dR AD) = Module.finrank K (D_dR A) := by
    rw [filtered_finrank_eq_finsum_gr FDD, filtered_finrank_eq_finsum_gr FD]
    simp_rw [hgr_dual]
    exact finsum_comp (g := fun i : ℤ => Module.finrank K (grPiece FD i))
      (fun i : ℤ => -i) (⟨neg_injective, fun i => ⟨-i, neg_neg i⟩⟩)
  have hdimAD : Module.finrank K (D_dR AD) =
      Module.finrank Qp (Module.Dual Qp V) := by
    rw [hdimD, hdimA, Subspace.dual_finrank_eq]
  have hFixedD : ∀ b : BdR, (∀ g : G, AD.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b := by
    intro b hb
    apply hFixed b
    intro g
    rw [← hDB]
    exact hb g
  have hadmD : IsDeRham AD := isDeRham_of_finrank_eq AD hFixedD hdimAD
  have hφinj : Function.Injective φ := dualMap_injective A AD ev φ hφ
  have hdimφ : Module.finrank K (Module.Dual K (D_dR A)) =
      Module.finrank K (D_dR AD) := by
    rw [Subspace.dual_finrank_eq, hdimD]
  have hφsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimφ).mp hφinj
  refine ⟨hadmD, ⟨hφinj, hφsurj⟩, ?_⟩
  intro i
  have hle := dual_target_fil_le_map A AD FilB hFilB_mul hFilB_one_disjoint
    FD FDD hFD hFDD ev hev φ hφ hφsurj i
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hfilRank : Module.finrank K ((dualFil FD).Fil i) =
      Module.finrank K (FDD.Fil i) :=
    fil_finrank_eq_of_gr_finrank_eq (dualFil FD) FDD
      (fun n => (dualFil_gr_finrank FD n).trans (hgr_dual n).symm) i
  have hmapRank : Module.finrank K (((dualFil FD).Fil i).map φ) =
      Module.finrank K ((dualFil FD).Fil i) := by
    have hrange : LinearMap.range
        (φ.domRestrict ((dualFil FD).Fil i)) = ((dualFil FD).Fil i).map φ := by
      ext x
      simp
    rw [← hrange, LinearMap.finrank_range_of_inj]
    intro x y hxy
    exact Subtype.ext (hφinj hxy)
  rw [hmapRank]
  exact hfilRank.symm

end BrinonConrad_6_3_3

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Prop_6_3_3



