/- @problem
id:          NT-0174
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P203
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch7_P203.lean
status:      in-review
targets:     ex_7_6_a, ex_7_6_b, ex_7_6_c, ex_7_6_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/184
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.EllipticCurve.PointTopology

namespace GTM106Arith_Ch7_P203

open ValuativeRel
open LeanNTBench.EllipticCurve
open scoped WeierstrassCurve.Projective

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace GTM106.NumberTheoryBenchmark.Ch7

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private def normalizedVectors (N : ℕ) (i : Fin (N + 1)) :
    Set (Fin (N + 1) → K) :=
  {v | (∀ j, v j ∈ 𝒪[K]) ∧ valuation K (v i) = 1}

private theorem normalizedVectors_compact (N : ℕ) (i : Fin (N + 1)) :
    IsCompact (normalizedVectors K N i) := by
  have hc : IsCompact {v : Fin (N + 1) → K | ∀ j, v j ∈ 𝒪[K]} := by
    convert (isCompact_univ_pi (fun _ : Fin (N + 1) =>
      IsNonarchimedeanLocalField.isCompact_closedBall K 1)) using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      (valuation K).mem_integer_iff]
  have hs : IsClosed {x : K | valuation K x = 1} := by
    convert (valuation K).isClosed_sphere 1 using 1
    ext x
    exact (valuation K).restrict_eq_one_iff.symm
  have ht : IsClosed {v : Fin (N + 1) → K | valuation K (v i) = 1} :=
    hs.preimage (show Continuous (fun v : Fin (N + 1) → K => v i) from continuous_apply i)
  have heq : normalizedVectors K N i =
      {v : Fin (N + 1) → K | ∀ j, v j ∈ 𝒪[K]} ∩
        {v | valuation K (v i) = 1} := by
    ext v
    rfl
  rw [heq]
  exact hc.inter_right ht

private theorem normalizedVectors_nonzero (N : ℕ) (i : Fin (N + 1))
    (v : normalizedVectors K N i) : (v.1 : Fin (N + 1) → K) ≠ 0 := by
  intro hv
  have hi := v.2.2
  simp [hv] at hi

private noncomputable def normalizedVectorsToProjective (N : ℕ) (i : Fin (N + 1)) :
    normalizedVectors K N i → Projectivization K (Fin (N + 1) → K) :=
  fun v => Projectivization.mk K v.1 (normalizedVectors_nonzero K N i v)

private theorem normalizedVectorsToProjective_continuous (N : ℕ) (i : Fin (N + 1)) :
    @Continuous _ _ _ (projectiveTopology K N)
      (normalizedVectorsToProjective K N i) := by
  let f : normalizedVectors K N i → {v : Fin (N + 1) → K // v ≠ 0} :=
    fun v => ⟨v.1, normalizedVectors_nonzero K N i v⟩
  have hf : Continuous f := by
    exact continuous_subtype_val.subtype_mk _
  letI : TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
    projectiveTopology K N
  change Continuous (fun v => Projectivization.mk K (f v).1 (f v).2)
  exact continuous_coinduced_rng.comp hf

private theorem normalizedVectorsToProjective_surjective_union (N : ℕ) :
    (⋃ i : Fin (N + 1), Set.range (normalizedVectorsToProjective K N i)) =
      Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let v := p.rep
  have hv : v ≠ 0 := p.rep_nonzero
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Fin (N + 1))).exists_max_image
    (fun j => valuation K (v j)) Finset.univ_nonempty
  have hvi : v i ≠ 0 := by
    intro h
    have hzero : ∀ j, v j = 0 := by
      intro j
      have hj := hi j (Finset.mem_univ j)
      simp [h] at hj
      exact hj
    exact hv (funext hzero)
  let w : Fin (N + 1) → K := fun j => v j / v i
  have hwi : valuation K (w i) = 1 := by
    simp [w, hvi]
  have hwint : ∀ j, w j ∈ 𝒪[K] := by
    intro j
    apply (valuation K).mem_integer_iff (w j) |>.2
    simp only [w, map_div₀]
    exact (div_le_one₀ ((valuation K).pos_iff.mpr hvi)).mpr
      (hi j (Finset.mem_univ j))
  let wn : normalizedVectors K N i := ⟨w, hwint, hwi⟩
  refine ⟨i, wn, ?_⟩
  dsimp [normalizedVectorsToProjective]
  rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(v i)⁻¹, ?_⟩
  ext j
  change (v i)⁻¹ * v j = v j / v i
  rw [div_eq_mul_inv, mul_comm]

/-- Silverman VII, Exercise 7.6(a): projective space over a local field is
compact in the quotient topology of its homogeneous coordinates. -/
theorem ex_7_6_a (N : ℕ) :
    @CompactSpace (Projectivization K (Fin (N + 1) → K))
      (projectiveTopology K N) := by
  letI : TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
    projectiveTopology K N
  apply isCompact_univ_iff.mp
  rw [← normalizedVectorsToProjective_surjective_union K N]
  apply isCompact_iUnion
  intro i
  letI : CompactSpace (normalizedVectors K N i) :=
    isCompact_iff_compactSpace.mp (normalizedVectors_compact K N i)
  exact isCompact_range (normalizedVectorsToProjective_continuous K N i)

/-- The homogeneous Weierstrass equation cuts out a closed subset of the
nonzero coordinate vectors. -/
private theorem weierstrassEquation_closed_nonzero
    (W : WeierstrassCurve K) :
    IsClosed {v : {v : Fin 3 → K // v ≠ 0} |
      W.toProjective.Equation v.1} := by
  letI : IsTopologicalDivisionRing K := inferInstance
  haveI : T2Space K := by
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hc : Continuous
      (fun v : Fin 3 → K => MvPolynomial.eval v W.toProjective.polynomial) :=
    MvPolynomial.continuous_eval _
  have hs : IsClosed {v : Fin 3 → K | W.toProjective.Equation v} := by
    change IsClosed {v : Fin 3 → K |
      MvPolynomial.eval v W.toProjective.polynomial = 0}
    exact isClosed_eq hc continuous_const
  exact hs.preimage continuous_subtype_val

private theorem weierstrassEquation_closed_projective
    (W : WeierstrassCurve K) :
    @IsClosed (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | W.toProjective.Equation p.rep} := by
  rw [projectiveTopology, isClosed_coinduced]
  convert weierstrassEquation_closed_nonzero K W using 1
  ext v
  change W.toProjective.Equation
      (Projectivization.mk K v.1 v.2).rep ↔
    W.toProjective.Equation v.1
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  exact (W.toProjective.equation_smul v.1 u.isUnit)

private theorem weierstrassEmbedding_range_eq_equation
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Set.range (weierstrassEmbedding K W) =
      {p : Projectivization K (Fin 3 → K) |
        W.toProjective.Equation p.rep} := by
  ext p
  constructor
  · rintro ⟨P, rfl⟩
    cases P with
    | zero =>
      change W.toProjective.Equation
        (Projectivization.mk K ![(0 : K), 1, 0] _).rep
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
          intro h
          have := congrArg (fun v : Fin 3 → K => v 1) h
          simp at this)
      rw [← hu]
      exact (W.toProjective.equation_smul ![(0 : K), 1, 0] u.isUnit).mpr
        W.toProjective.equation_zero
    | some x y h =>
      change W.toProjective.Equation
        (Projectivization.mk K ![x, y, 1] _).rep
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro hz
          have := congrArg (fun v : Fin 3 → K => v 2) hz
          simp at this)
      rw [← hu]
      exact (W.toProjective.equation_smul ![x, y, 1] u.isUnit).mpr
        ((W.toProjective.equation_some x y).mpr h.1)
  · intro hp
    let v := p.rep
    have hv : v ≠ 0 := p.rep_nonzero
    by_cases hz : v 2 = 0
    · have hx : v 0 = 0 :=
        W.toProjective.X_eq_zero_of_Z_eq_zero hp hz
      have hy : v 1 ≠ 0 := by
        intro hy
        apply hv
        funext j
        fin_cases j <;> simpa [hx, hy, hz]
      have heq : p = weierstrassEmbedding K W 0 := by
        rw [← p.mk_rep]
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨v 1, ?_⟩
        ext j
        fin_cases j <;> simp [Pi.smul_apply, v, hx, hz]
      exact ⟨0, heq.symm⟩
    · let x : K := v 0 / v 2
      let y : K := v 1 / v 2
      have hxy : W.toAffine.Equation x y :=
        (W.toProjective.equation_of_Z_ne_zero hz).mp hp
      let P : W.toAffine.Point := .some x y
        ((W.toAffine.equation_iff_nonsingular).mp hxy)
      refine ⟨P, ?_⟩
      change Projectivization.mk K ![x, y, 1] _ = p
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨(v 2)⁻¹, ?_⟩
      ext j
      fin_cases j <;> simp [Pi.smul_apply, x, y, v, hz, div_eq_mul_inv, mul_comm]

private theorem weierstrassPoint_compact
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @CompactSpace W.toAffine.Point (pointTopology K W) := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : CompactSpace (Projectivization K (Fin 3 → K)) :=
    ex_7_6_a K 2
  have hclosed : IsClosed (Set.range (weierstrassEmbedding K W)) := by
    rw [weierstrassEmbedding_range_eq_equation K W]
    exact weierstrassEquation_closed_projective K W
  have hemb : Topology.IsClosedEmbedding (weierstrassEmbedding K W) := by
    exact ⟨(weierstrassEmbedding_injective K W).isEmbedding_induced, hclosed⟩
  exact hemb.compactSpace

private theorem isOpen_valuation_lt_one :
    IsOpen {x : K | valuation K x < 1} := by
  convert (valuation K).isOpen_ball 1 using 1
  ext x
  simpa using (valuation K).restrict_lt_iff_lt_embedding (x := x) (g := 1) |>.symm

private theorem residue_fiber_open (a : 𝓀[K]) :
    IsOpen {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = a} := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
  have hker : IsOpen {y : 𝒪[K] |
      IsLocalRing.residue 𝒪[K] y = 0} := by
    have heq : {y : 𝒪[K] | IsLocalRing.residue 𝒪[K] y = 0} =
        (Subtype.val : 𝒪[K] → K) ⁻¹' {z : K | valuation K z < 1} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      rw [IsLocalRing.residue_eq_zero_iff]
      rw [IsLocalRing.mem_maximalIdeal]
      rw [mem_nonunits_iff]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
    rw [heq]
    exact (isOpen_valuation_lt_one K).preimage continuous_subtype_val
  letI : IsTopologicalAddGroup 𝒪[K] := inferInstance
  have hcoset : IsOpen ((fun z : 𝒪[K] => x + z) '' {y : 𝒪[K] |
      IsLocalRing.residue 𝒪[K] y = 0}) :=
    (Homeomorph.addLeft x).isOpenMap _ hker
  convert hcoset using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - x, ?_, by simp⟩
    simp [map_sub, hy]
  · rintro ⟨z, hz, rfl⟩
    simpa [map_add, hz]

private theorem field_residue_fiber_open (a : 𝓀[K]) :
    IsOpen {x : K | ∃ (hx : x ∈ 𝒪[K]),
      IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]) = a} := by
  have hi : IsOpen (𝒪[K] : Set K) := (valuation K).isOpen_integer
  let S : Set 𝒪[K] := {x | IsLocalRing.residue 𝒪[K] x = a}
  have hs : IsOpen S := residue_fiber_open K a
  have himage : IsOpen ((Subtype.val : 𝒪[K] → K) '' S) :=
    hi.isOpenMap_subtype_val S hs
  convert himage using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨⟨x, hx⟩, hr, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

private theorem field_residue_pair_fiber_open (a b : 𝓀[K]) :
    IsOpen {p : K × K |
      (∃ (hx : p.1 ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
      (∃ (hy : p.2 ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} := by
  exact ((field_residue_fiber_open K a).preimage continuous_fst).inter
    ((field_residue_fiber_open K b).preimage continuous_snd)

private theorem smooth_residue_pair_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    IsOpen {p : K × K |
      ∃ (a b : 𝓀[K]),
        (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
        (∃ (hx : p.1 ∈ 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
        (∃ (hy : p.2 ∈ 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} := by
  classical
  have heq :
      {p : K × K |
        ∃ (a b : 𝓀[K]),
          (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
          (∃ (hx : p.1 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
          (∃ (hy : p.2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} =
      ⋃ a : 𝓀[K], ⋃ b : 𝓀[K],
        if (W.reduction 𝒪[K]).toAffine.Nonsingular a b then
          {p : K × K |
            (∃ (hx : p.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : p.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)}
        else ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    aesop
  rw [heq]
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro b
  split_ifs
  · exact field_residue_pair_fiber_open K a b
  · exact isOpen_empty

private theorem projective_z_ne_zero_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 2 ≠ 0} := by
  rw [projectiveTopology, isOpen_coinduced]
  have hs : IsOpen {v : Fin 3 → K | v 2 ≠ 0} := by
    haveI : T2Space K := by
      letI : IsTopologicalDivisionRing K := inferInstance
      apply IsTopologicalAddGroup.t2Space_of_zero_sep
      intro x hx
      refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
      · rw [IsValuativeTopology.mem_nhds_zero_iff]
        exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
          intro y hy
          exact hy⟩
      · simp
    exact (isOpen_ne (x := (0 : K))).preimage
      (show Continuous (fun v : Fin 3 → K => v 2) from continuous_apply 2)
  have ht : IsOpen {v : {v : Fin 3 → K // v ≠ 0} | v.1 2 ≠ 0} :=
    hs.preimage continuous_subtype_val
  convert ht using 1
  ext v
  change (Projectivization.mk K v.1 v.2).rep 2 ≠ 0 ↔ v.1 2 ≠ 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def]

private theorem projective_y_ne_zero_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 1 ≠ 0} := by
  rw [projectiveTopology, isOpen_coinduced]
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hs : IsOpen {v : Fin 3 → K | v 1 ≠ 0} :=
    (isOpen_ne (x := (0 : K))).preimage
      (show Continuous (fun v : Fin 3 → K => v 1) from continuous_apply 1)
  have ht : IsOpen {v : {v : Fin 3 → K // v ≠ 0} | v.1 1 ≠ 0} :=
    hs.preimage continuous_subtype_val
  convert ht using 1
  ext v
  change (Projectivization.mk K v.1 v.2).rep 1 ≠ 0 ↔ v.1 1 ≠ 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def]

private theorem projective_affine_coord_continuous (j : Fin 3) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0}
      K
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => p.1.rep j / p.1.rep 2) := by
  let π : {v : Fin 3 → K // v ≠ 0} →
      Projectivization K (Fin 3 → K) :=
    fun v => Projectivization.mk K v.1 v.2
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have hπ : Topology.IsQuotientMap π := by
    refine ⟨?_, rfl⟩
    intro p
    exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩
  have hopen : IsOpen {p : Projectivization K (Fin 3 → K) |
      p.rep 2 ≠ 0} := projective_z_ne_zero_open K
  have hπ' := hπ.restrictPreimage_isOpen hopen
  let f : {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} → K :=
    fun p => p.1.rep j / p.1.rep 2
  change Continuous f
  rw [hπ'.continuous_iff]
  have hcont : Continuous
      (fun v : {v : {v : Fin 3 → K // v ≠ 0} |
          π v ∈ {p | p.rep 2 ≠ 0}} => v.1.1 j / v.1.1 2) := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply Continuous.div
    · exact (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply 2).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro v
      have hz := v.2
      change (π v.1).rep 2 ≠ 0 at hz
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
      rw [← hu] at hz
      simpa [Pi.smul_apply, Units.smul_def] using hz
  convert hcont using 1
  funext v
  change (π v.1).rep j / (π v.1).rep 2 =
    v.1.1 j / v.1.1 2
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem projective_affine_xy_continuous :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0}
      (K × K)
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => (p.1.rep 0 / p.1.rep 2, p.1.rep 1 / p.1.rep 2)) := by
  letI : TopologicalSpace
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} :=
    TopologicalSpace.induced Subtype.val (projectiveTopology K 2)
  exact (projective_affine_coord_continuous K 0).prodMk
    (projective_affine_coord_continuous K 1)

private theorem point_affine_branch_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 2 ≠ 0}
  have hU : IsOpen U := projective_z_ne_zero_open K
  have hxy : Continuous
      (fun p : U => (p.1.rep 0 / p.1.rep 2,
        p.1.rep 1 / p.1.rep 2)) :=
    projective_affine_xy_continuous K
  have hres : IsOpen {p : U |
      (p.1.rep 0 / p.1.rep 2,
        p.1.rep 1 / p.1.rep 2) ∈
          {q : K × K | ∃ (a b : 𝓀[K]),
            (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
            (∃ (hx : q.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : q.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.2, hy⟩ : 𝒪[K]) = b)}} :=
    (smooth_residue_pair_open K W).preimage hxy
  have himage : IsOpen ((Subtype.val : U → Projectivization K (Fin 3 → K)) ''
      {p : U |
        (p.1.rep 0 / p.1.rep 2, p.1.rep 1 / p.1.rep 2) ∈
          {q : K × K | ∃ (a b : 𝓀[K]),
            (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
            (∃ (hx : q.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : q.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.2, hy⟩ : 𝒪[K]) = b)}}) :=
    hU.isOpenMap_subtype_val _ hres
  have hpull := himage.preimage
    (show Continuous (weierstrassEmbedding K W) from continuous_induced_dom)
  convert hpull using 1
  ext P
  cases P with
  | zero =>
    have hz : (weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.zero)).rep 2 = 0 := by
      change
        (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 = 0
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 1) he
          simp at this)
      rw [← hu]
      simp [Pi.smul_apply, Units.smul_def]
    constructor
    · rintro ⟨x, y, h, heq, _, _⟩
      cases heq
    · rintro ⟨q, hq, heq⟩
      have hqz : q.1.rep 2 ≠ 0 := q.2
      exact (hqz (heq ▸ hz)).elim
  | some x y h =>
    have hcoords :
        (weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)).rep 0 /
          (weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)).rep 2 = x ∧
        (weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)).rep 1 /
          (weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)).rep 2 = y := by
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      change
        (Projectivization.mk K ![x, y, 1] _).rep 0 /
          (Projectivization.mk K ![x, y, 1] _).rep 2 = x ∧
        (Projectivization.mk K ![x, y, 1] _).rep 1 /
          (Projectivization.mk K ![x, y, 1] _).rep 2 = y
      rw [← hu]
      simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]
    have hz : (weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.some x y h)).rep 2 ≠ 0 := by
      change (Projectivization.mk K ![x, y, 1] _).rep 2 ≠ 0
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu]
      simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
    change
      (∃ (x' y' : K) (h' : W.toAffine.Nonsingular x' y'),
        (WeierstrassCurve.Affine.Point.some x y h) = .some x' y' h' ∧
        x' ∈ 𝒪[K] ∧
        IsNonsingularReduced K W
          (pointReduction K W (.some x y h))) ↔
      ∃ q : U,
        (∃ (a b : 𝓀[K]),
          (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
          (∃ (hx : q.1.rep 0 / q.1.rep 2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K]
              (⟨q.1.rep 0 / q.1.rep 2, hx⟩ : 𝒪[K]) = a) ∧
          (∃ (hy : q.1.rep 1 / q.1.rep 2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K]
              (⟨q.1.rep 1 / q.1.rep 2, hy⟩ : 𝒪[K]) = b)) ∧
        q.1 = weierstrassEmbedding K W (.some x y h)
    constructor
    · rintro ⟨x', y', h', heq, hx', hs⟩
      have hxx : x' = x := by
        cases heq
        rfl
      have hyy : y' = y := by
        cases heq
        rfl
      subst x'
      subst y'
      have hy : y ∈ 𝒪[K] := y_mem_integer_of_x_mem_integer K W h.1 hx'
      let xi : 𝒪[K] := ⟨x, hx'⟩
      let yi : 𝒪[K] := ⟨y, hy⟩
      have hsxy :
          (W.reduction 𝒪[K]).toAffine.Nonsingular
            (IsLocalRing.residue 𝒪[K] xi)
            (IsLocalRing.residue 𝒪[K] yi) := by
        simpa [pointReduction, hx', IsNonsingularReduced, xi, yi] using hs
      refine ⟨⟨weierstrassEmbedding K W (.some x y h), hz⟩, ?_, rfl⟩
      refine ⟨_, _, hsxy, ?_, ?_⟩
      · rw [hcoords.1]
        exact ⟨hx', rfl⟩
      · rw [hcoords.2]
        exact ⟨hy, rfl⟩
    · rintro ⟨q, ⟨a, b, hsab, hxa, hyb⟩, hq⟩
      rw [hq, hcoords.1] at hxa
      rw [hq, hcoords.2] at hyb
      obtain ⟨hx, hra⟩ := hxa
      obtain ⟨hy, hrb⟩ := hyb
      refine ⟨x, y, h, rfl, hx, ?_⟩
      have hsxy :
          (W.reduction 𝒪[K]).toAffine.Nonsingular
            (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        rw [hra, hrb]
        exact hsab
      simpa [pointReduction, hx, IsNonsingularReduced] using hsxy

private theorem projective_y_coord_continuous (j : Fin 3) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0}
      K
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => p.1.rep j / p.1.rep 1) := by
  let π : {v : Fin 3 → K // v ≠ 0} →
      Projectivization K (Fin 3 → K) :=
    fun v => Projectivization.mk K v.1 v.2
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have hπ : Topology.IsQuotientMap π := by
    refine ⟨?_, rfl⟩
    intro p
    exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩
  have hopen : IsOpen {p : Projectivization K (Fin 3 → K) |
      p.rep 1 ≠ 0} := projective_y_ne_zero_open K
  have hπ' := hπ.restrictPreimage_isOpen hopen
  let f : {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0} → K :=
    fun p => p.1.rep j / p.1.rep 1
  change Continuous f
  rw [hπ'.continuous_iff]
  have hcont : Continuous
      (fun v : {v : {v : Fin 3 → K // v ≠ 0} |
          π v ∈ {p | p.rep 1 ≠ 0}} => v.1.1 j / v.1.1 1) := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply Continuous.div
    · exact (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro v
      have hz := v.2
      change (π v.1).rep 1 ≠ 0 at hz
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
      rw [← hu] at hz
      simpa [Pi.smul_apply, Units.smul_def] using hz
  convert hcont using 1
  funext v
  change (π v.1).rep j / (π v.1).rep 1 =
    v.1.1 j / v.1.1 1
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem projective_infinity_neighborhood_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 1 ≠ 0 ∧
        valuation K (p.rep 0 / p.rep 1) < 1 ∧
        valuation K (p.rep 2 / p.rep 1) < 1} := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 1 ≠ 0}
  have hU : IsOpen U := projective_y_ne_zero_open K
  have h0 : @IsOpen U (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      {p | valuation K (p.1.rep 0 / p.1.rep 1) < 1} :=
    (isOpen_valuation_lt_one K).preimage (projective_y_coord_continuous K 0)
  have h2 : @IsOpen U (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      {p | valuation K (p.1.rep 2 / p.1.rep 1) < 1} :=
    (isOpen_valuation_lt_one K).preimage (projective_y_coord_continuous K 2)
  have hsub := h0.inter h2
  have himage : IsOpen ((Subtype.val : U → Projectivization K (Fin 3 → K)) ''
      {p : U | valuation K (p.1.rep 0 / p.1.rep 1) < 1 ∧
        valuation K (p.1.rep 2 / p.1.rep 1) < 1}) :=
    hU.isOpenMap_subtype_val _ hsub
  convert himage using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hp, h0p, h2p⟩
    exact ⟨⟨p, hp⟩, ⟨h0p, h2p⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, hq.1, hq.2⟩

private theorem infinity_neighborhood_reduces_zero
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : let p := weierstrassEmbedding K W P
      p.rep 1 ≠ 0 ∧
        valuation K (p.rep 0 / p.rep 1) < 1 ∧
        valuation K (p.rep 2 / p.rep 1) < 1) :
    pointReduction K W P = 0 := by
  cases P with
  | zero =>
    rfl
  | some x y h =>
    have hy0 : y ≠ 0 := by
      dsimp [weierstrassEmbedding] at hP
      obtain ⟨hy, _, _⟩ := hP
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu] at hy
      simpa [Pi.smul_apply, Units.smul_def] using hy
    have hxyz : valuation K (1 / y) < 1 := by
      dsimp [weierstrassEmbedding] at hP
      obtain ⟨_, _, hz⟩ := hP
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu] at hz
      change valuation K ((u : K) * 1 / ((u : K) * y)) < 1 at hz
      rw [mul_div_mul_left (1 : K) y u.ne_zero] at hz
      exact hz
    have hxy : x ∉ 𝒪[K] := by
      intro hx
      have hy := y_mem_integer_of_x_mem_integer K W h.1 hx
      have hyval : valuation K y ≤ 1 := hy
      have hquot : 1 < valuation K y := by
        have hvalpos : 0 < valuation K y := (valuation K).pos_iff.mpr hy0
        rw [one_div, map_inv₀] at hxyz
        exact (inv_lt_one₀ hvalpos).mp hxyz
      exact (not_lt_of_ge hyval) hquot
    simp [pointReduction, hxy]

private theorem point_infinity_neighborhood_open
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  exact (projective_infinity_neighborhood_open K).preimage
    (show @Continuous _ _ (pointTopology K W) (projectiveTopology K 2)
      (weierstrassEmbedding K W) from continuous_induced_dom)

private theorem reduction_kernel_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | pointReduction K W P = 0} := by
  have heq : {P : W.toAffine.Point | pointReduction K W P = 0} =
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} := by
    ext P
    constructor
    · intro hP
      cases P with
      | zero =>
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.zero)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
            intro h
            have := congrArg (fun v : Fin 3 → K => v 1) h
            simp at this)
        have hp : p.rep = u • ![(0 : K), 1, 0] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
        constructor <;> rw [hp] <;>
          simp [Pi.smul_apply, Units.smul_def]
      | some x y h =>
        have hx : x ∉ 𝒪[K] := by
          intro hx
          simp [pointReduction, hx] at hP
        have hval := valuation_x_lt_valuation_y_of_nonintegral_x K W h.1 hx
        have hxgt : 1 < valuation K x := lt_of_not_ge hx
        have hygt : 1 < valuation K y := hxgt.trans hval
        have hy : y ≠ 0 := by
          intro heq
          simp [heq] at hygt
        have hxy : valuation K (x / y) < 1 := by
          rw [map_div₀]
          exact (div_lt_one₀ (zero_lt_one.trans hygt)).mpr hval
        have hzy : valuation K (1 / y) < 1 := by
          simpa [one_div] using inv_lt_one_of_one_lt₀ hygt
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
            intro heq
            have := congrArg (fun v : Fin 3 → K => v 2) heq
            simp at this)
        have hp : p.rep = u • ![x, y, 1] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using mul_ne_zero u.ne_zero hy
        constructor
        · rw [hp]
          change valuation K ((u : K) * x / ((u : K) * y)) < 1
          rw [mul_div_mul_left x y u.ne_zero]
          exact hxy
        · rw [hp]
          change valuation K ((u : K) * 1 / ((u : K) * y)) < 1
          rw [mul_div_mul_left (1 : K) y u.ne_zero]
          exact hzy
    · intro hP
      exact infinity_neighborhood_reduces_zero K W P hP
  rw [heq]
  exact point_infinity_neighborhood_open K W

private theorem smooth_reduction_open_of_affine_branch
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (hAffine : @IsOpen W.toAffine.Point (pointTopology K W)
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)}) :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | IsNonsingularReduced K W (pointReduction K W P)} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  have hInf := point_infinity_neighborhood_open K W
  have heq :
      {P : W.toAffine.Point |
        IsNonsingularReduced K W (pointReduction K W P)} =
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} ∪
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)} := by
    ext P
    constructor
    · intro hs
      cases P with
      | zero =>
        left
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.zero)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
            intro h
            have := congrArg (fun v : Fin 3 → K => v 1) h
            simp at this)
        have hp : p.rep = u • ![(0 : K), 1, 0] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
        constructor <;> rw [hp] <;>
          simp [Pi.smul_apply, Units.smul_def]
      | some x y h =>
        by_cases hx : x ∈ 𝒪[K]
        · right
          exact ⟨x, y, h, rfl, hx, hs⟩
        · left
          have hnorm :=
            nonintegral_x_normalized_coordinates K W h.1 hx
          obtain ⟨hy, hxi, hzi, hresx, hresz⟩ := hnorm
          have hvalx : valuation K (x / y) < 1 := by
            have hstrict : (⟨x / y, hxi⟩ : 𝒪[K]) ∈
                IsLocalRing.maximalIdeal 𝒪[K] :=
              (IsLocalRing.residue_eq_zero_iff _).mp hresx
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
              Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hstrict
            exact hstrict
          have hvalz : valuation K (1 / y) < 1 := by
            have hstrict : (⟨1 / y, hzi⟩ : 𝒪[K]) ∈
                IsLocalRing.maximalIdeal 𝒪[K] :=
              (IsLocalRing.residue_eq_zero_iff _).mp hresz
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
              Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hstrict
            exact hstrict
          let p := weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)
          obtain ⟨u, hu⟩ :=
            Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
              intro he
              have := congrArg (fun v : Fin 3 → K => v 2) he
              simp at this)
          have hp : p.rep = u • ![x, y, 1] := hu.symm
          constructor
          · rw [hp]
            simpa [Pi.smul_apply, Units.smul_def, hy] using
              mul_ne_zero u.ne_zero hy
          constructor
          · rw [hp]
            change valuation K ((u : K) * x / ((u : K) * y)) < 1
            rw [mul_div_mul_left x y u.ne_zero]
            exact hvalx
          · rw [hp]
            change valuation K ((u : K) * 1 / ((u : K) * y)) < 1
            rw [mul_div_mul_left (1 : K) y u.ne_zero]
            exact hvalz
    · rintro (hInf | hAff)
      · have hzero := infinity_neighborhood_reduces_zero K W P hInf
        simp [hzero, IsNonsingularReduced]
      · rcases hAff with ⟨x, y, h, rfl, _, hs⟩
        exact hs
  rw [heq]
  exact hInf.union hAffine

private theorem finite_quotient_of_open_smooth
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (E₀ : AddSubgroup W.toAffine.Point)
    (hopen : @IsOpen W.toAffine.Point (pointTopology K W) (E₀ : Set _))
    (htrans : ∀ P : W.toAffine.Point,
      @Continuous _ _ (pointTopology K W) (pointTopology K W)
        (fun Q : W.toAffine.Point => Q + P)) :
    Finite (W.toAffine.Point ⧸ E₀) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : CompactSpace W.toAffine.Point := weierstrassPoint_compact K W
  haveI : SeparatelyContinuousAdd W.toAffine.Point := by
    constructor
    · intro P
      simpa [add_comm] using htrans P
    · intro P
      exact htrans P
  exact AddSubgroup.quotient_finite_of_isOpen E₀ hopen

private theorem affine_point_section_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let f : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} →
      {v : Fin 3 → K // v ≠ 0} := fun xy =>
    ⟨![xy.1.1, xy.1.2, 1], by
      intro hz
      have h := congrArg (fun v : Fin 3 → K => v 2) hz
      simp at h⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_const
  apply continuous_induced_rng.mpr
  change Continuous
    (fun xy : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} =>
      Projectivization.mk K (f xy).1 (f xy).2)
  exact continuous_coinduced_rng.comp hf

private theorem point_affine_xy_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Continuous
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0}
      (K × K)
      (TopologicalSpace.induced Subtype.val (pointTopology K W))
      inferInstance
      (fun P => ((weierstrassEmbedding K W P.1).rep 0 /
          (weierstrassEmbedding K W P.1).rep 2,
        (weierstrassEmbedding K W P.1).rep 1 /
          (weierstrassEmbedding K W P.1).rep 2)) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let f : {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} →
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} :=
    fun P => ⟨weierstrassEmbedding K W P.1, P.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (show Continuous (weierstrassEmbedding K W) from
      continuous_induced_dom).comp continuous_subtype_val
  exact (projective_affine_xy_continuous K).comp hf

private theorem embedding_some_xy
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y : K) (h : W.toAffine.Nonsingular x y) :
    (weierstrassEmbedding K W (.some x y h)).rep 2 ≠ 0 ∧
      (weierstrassEmbedding K W (.some x y h)).rep 0 /
        (weierstrassEmbedding K W (.some x y h)).rep 2 = x ∧
      (weierstrassEmbedding K W (.some x y h)).rep 1 /
        (weierstrassEmbedding K W (.some x y h)).rep 2 = y := by
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
      intro he
      have hz := congrArg (fun v : Fin 3 → K => v 2) he
      simp at hz)
  change (Projectivization.mk K ![x, y, 1] _).rep 2 ≠ 0 ∧
    (Projectivization.mk K ![x, y, 1] _).rep 0 /
      (Projectivization.mk K ![x, y, 1] _).rep 2 = x ∧
    (Projectivization.mk K ![x, y, 1] _).rep 1 /
      (Projectivization.mk K ![x, y, 1] _).rep 2 = y
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem embedding_zero_z_eq_zero
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (weierstrassEmbedding K W 0).rep 2 = 0 := by
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
      intro heq
      have := congrArg (fun v : Fin 3 → K => v 1) heq
      simp at this)
  change (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 = 0
  rw [← hu]
  simp [Pi.smul_apply]

private noncomputable def affinePointChartHomeomorph
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Homeomorph {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0}
      inferInstance (TopologicalSpace.induced Subtype.val (pointTopology K W)) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let f : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} →
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} :=
    fun xy => ⟨WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2,
      (embedding_some_xy K W xy.1.1 xy.1.2 xy.2).1⟩
  let g : {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} →
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
    | ⟨.zero, h⟩ => False.elim (h (embedding_zero_z_eq_zero K W))
    | ⟨.some x y hp, _⟩ => ⟨(x, y), hp⟩
  have hfg : Function.LeftInverse g f := by
    intro xy
    rfl
  have hgf : Function.RightInverse g f := by
    intro ⟨P, hP⟩
    cases P with
    | zero => exact False.elim (hP (embedding_zero_z_eq_zero K W))
    | some x y hp => apply Subtype.ext; rfl
  have hf : Continuous f := (affine_point_section_continuous K W).subtype_mk _
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    have heq : (fun P => (g P).1) =
        (fun P : {P : W.toAffine.Point |
            (weierstrassEmbedding K W P).rep 2 ≠ 0} =>
          ((weierstrassEmbedding K W P.1).rep 0 /
              (weierstrassEmbedding K W P.1).rep 2,
            (weierstrassEmbedding K W P.1).rep 1 /
              (weierstrassEmbedding K W P.1).rep 2)) := by
      funext P
      obtain ⟨P, hP⟩ := P
      cases P with
      | zero => exact False.elim (hP (embedding_zero_z_eq_zero K W))
      | some x y hp =>
        obtain ⟨_, hx, hy⟩ := embedding_some_xy K W x y hp
        simp [g, hx, hy]
    rw [heq]
    exact point_affine_xy_continuous K W
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

private theorem affine_translation_of_x_ne_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX xy.1.1 x₂
          (W.toAffine.slope xy.1.1 x₂ xy.1.2 y₂))
        (W.toAffine.addY xy.1.1 x₂ xy.1.2
          (W.toAffine.slope xy.1.1 x₂ xy.1.2 y₂))
        (W.toAffine.nonsingular_add xy.2.1 h₂
          (fun h => xy.2.2 h.1))) := by
  letI : IsTopologicalDivisionRing K := inferInstance
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let x : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => xy.1.1
  let y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => xy.1.2
  have hxc : Continuous x := continuous_fst.comp continuous_subtype_val
  have hyc : Continuous y := continuous_snd.comp continuous_subtype_val
  let s : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.slope (x xy) x₂ (y xy) y₂
  have hsc : Continuous s := by
    have heq : s = fun xy => (y xy - y₂) / (x xy - x₂) := by
      funext xy
      exact W.toAffine.slope_of_X_ne xy.2.2
    rw [heq]
    apply Continuous.div (hyc.sub continuous_const)
      (hxc.sub continuous_const)
    intro xy
    exact sub_ne_zero.mpr xy.2.2
  let X : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.addX (x xy) x₂ (s xy)
  have hX : Continuous X := by
    dsimp [X, WeierstrassCurve.Affine.addX]
    fun_prop
  let Y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.addY (x xy) x₂ (y xy) (s xy)
  have hY : Continuous Y := by
    dsimp [Y, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
    fun_prop
  let F : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} →
      {uv : K × K // W.toAffine.Nonsingular uv.1 uv.2} :=
    fun xy => ⟨(X xy, Y xy), W.toAffine.nonsingular_add xy.2.1 h₂
      (fun h => xy.2.2 h.1)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact hX.prodMk hY
  exact (affine_point_section_continuous K W).comp hF

private theorem affine_translation_of_x_ne_continuous'
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  convert affine_translation_of_x_ne_continuous K W x₂ y₂ h₂ using 1
  funext xy
  exact (WeierstrassCurve.Affine.Point.add_some
    (fun h => xy.2.2 h.1))

private theorem smooth_reduction_neg
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P)) :
    IsNonsingularReduced K W (pointReduction K W (-P)) := by
  cases P with
  | zero => simpa [pointReduction, IsNonsingularReduced]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hx : x ∈ 𝒪[K]
    · have hy : y ∈ 𝒪[K] := y_mem_integer_of_x_mem_integer K W h.1 hx
      have hny : W.toAffine.negY x y ∈ 𝒪[K] :=
        y_mem_integer_of_x_mem_integer K W
          ((W.toAffine.equation_neg x y).mpr h.1) hx
      have hr :
          IsLocalRing.residue 𝒪[K] (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) =
            (W.reduction 𝒪[K]).toAffine.negY
              (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
              (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        let xi : 𝒪[K] := ⟨x, hx⟩
        let yi : 𝒪[K] := ⟨y, hy⟩
        let U := W.integralModel 𝒪[K]
        have heq : U.toAffine.negY xi yi =
            (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) := by
          apply Subtype.ext
          change -y - (algebraMap 𝒪[K] K U.a₁) * x -
            algebraMap 𝒪[K] K U.a₃ = -y - W.a₁ * x - W.a₃
          rw [show algebraMap 𝒪[K] K U.a₁ = W.a₁ from
              W.integralModel_a₁_eq 𝒪[K],
            show algebraMap 𝒪[K] K U.a₃ = W.a₃ from
              W.integralModel_a₃_eq 𝒪[K]]
        rw [← heq]
        change IsLocalRing.residue 𝒪[K] (U.toAffine.negY xi yi) =
          (U.map (IsLocalRing.residue 𝒪[K])).toAffine.negY
            (IsLocalRing.residue 𝒪[K] xi)
            (IsLocalRing.residue 𝒪[K] yi)
        simp [WeierstrassCurve.Affine.negY]
      have hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
          (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
          (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        simpa [pointReduction, hx, IsNonsingularReduced] using hP
      have hn := ((W.reduction 𝒪[K]).toAffine.nonsingular_neg _ _).mpr hs
      rw [← hr] at hn
      simpa [pointReduction, hx, IsNonsingularReduced] using hn
    · simp [pointReduction, hx, IsNonsingularReduced]

private theorem integral_secant_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hres : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  classical
  let d : 𝒪[K] := (⟨x₁, hx₁⟩ : 𝒪[K]) - (⟨x₂, hx₂⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d ≠ 0 := by
    simpa [d, map_sub, sub_ne_zero] using hres
  have hdu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).mp hrd
  have hdval : valuation K (x₁ - x₂) = 1 := by
    have h := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hdu
    simpa [d] using h
  have hne : x₁ ≠ x₂ := by
    intro heq
    simp [heq] at hdval
  have hnum : valuation K (y₁ - y₂) ≤ 1 :=
    show y₁ - y₂ ∈ 𝒪[K] from sub_mem hy₁ hy₂
  rw [W.toAffine.slope_of_X_ne hne]
  apply ((valuation K).mem_integer_iff _).2
  rw [map_div₀, hdval, div_one]
  exact hnum

-- The finite-difference identity also computes the tangent branch when the
-- two x-coordinates coincide.
private theorem slope_eq_div_of_nonopposite
    (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hden : y₁ - W.toAffine.negY x₂ y₂ ≠ 0) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) /
        (y₁ - W.toAffine.negY x₂ y₂) := by
  by_cases hxx : x₁ = x₂
  · have hyne : y₁ ≠ W.toAffine.negY x₂ y₂ := sub_ne_zero.mp hden
    rw [W.toAffine.slope_of_Y_ne hxx hyne, ← hxx,
      ← (W.toAffine.Y_eq_of_X_eq hc₁ hc₂ hxx).resolve_right hyne]
    ring
  · rw [W.toAffine.slope_of_X_ne hxx,
      div_eq_div_iff (sub_ne_zero.mpr hxx) hden, WeierstrassCurve.Affine.negY]
    linear_combination (W.toAffine.equation_iff x₁ y₁).mp hc₁ -
      (W.toAffine.equation_iff x₂ y₂).mp hc₂

private theorem chord_cross_identity
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ - W.toAffine.negY x₂ y₂) =
      (x₁ - x₂) *
        (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) := by
  rw [WeierstrassCurve.Affine.negY]
  linear_combination (W.toAffine.equation_iff x₁ y₁).mp hc₁ -
    (W.toAffine.equation_iff x₂ y₂).mp hc₂

private theorem tangent_pole_is_inverse_point
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hD : y₁ - W.toAffine.negY x₂ y₂ = 0)
    (hN : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
      W.a₄ - W.a₁ * y₁ ≠ 0) :
    x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ := by
  have hcross := chord_cross_identity K W hc₁ hc₂
  have hprod : (x₁ - x₂) *
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
        W.a₄ - W.a₁ * y₁) = 0 := by
    rw [← hcross, hD, mul_zero]
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hN)
  · exact sub_eq_zero.mp hD

private theorem secant_pole_is_inverse_point
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hD : x₁ - x₂ = 0) (hN : y₁ - y₂ ≠ 0) :
    x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ := by
  have hx : x₁ = x₂ := sub_eq_zero.mp hD
  have hy : y₁ ≠ y₂ := sub_ne_zero.mp hN
  exact ⟨hx, (W.toAffine.Y_eq_of_X_eq hc₁ hc₂ hx).resolve_left hy⟩

private theorem affine_translation_of_nonopposite_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
        xy.2 ≠ W.toAffine.negY x₂ y₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  letI : IsTopologicalDivisionRing K := inferInstance
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let x : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K := fun xy => xy.1.1
  let y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K := fun xy => xy.1.2
  have hxc : Continuous x := continuous_fst.comp continuous_subtype_val
  have hyc : Continuous y := continuous_snd.comp continuous_subtype_val
  let s : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.slope (x xy) x₂ (y xy) y₂
  have hsc : Continuous s := by
    have heq : s = fun xy =>
        ((x xy) ^ 2 + (x xy) * x₂ + x₂ ^ 2 +
          W.a₂ * ((x xy) + x₂) + W.a₄ - W.a₁ * (y xy)) /
        ((y xy) - W.toAffine.negY x₂ y₂) := by
      funext xy
      exact slope_eq_div_of_nonopposite K W xy.2.1.1 h₂.1
        (sub_ne_zero.mpr xy.2.2)
    rw [heq]
    apply Continuous.div (by fun_prop) (hyc.sub continuous_const)
    intro xy
    exact sub_ne_zero.mpr xy.2.2
  let X : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.addX (x xy) x₂ (s xy)
  have hX : Continuous X := by
    dsimp [X, WeierstrassCurve.Affine.addX]
    fun_prop
  let Y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.addY (x xy) x₂ (y xy) (s xy)
  have hY : Continuous Y := by
    dsimp [Y, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
    fun_prop
  let F : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} →
      {uv : K × K // W.toAffine.Nonsingular uv.1 uv.2} :=
    fun xy => ⟨(X xy, Y xy), W.toAffine.nonsingular_add xy.2.1 h₂
      (fun h => xy.2.2 h.2)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact hX.prodMk hY
  have hEq : (fun xy : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      (fun xy => WeierstrassCurve.Affine.Point.some (X xy) (Y xy) (F xy).2) := by
    funext xy
    exact WeierstrassCurve.Affine.Point.add_some (fun h => xy.2.2 h.2)
  rw [hEq]
  exact (affine_point_section_continuous K W).comp hF

private def additionPoleA (W : WeierstrassCurve K)
    (x x₂ N D : K) : K :=
  N ^ 2 + W.a₁ * N * D - (W.a₂ + x + x₂) * D ^ 2

private def additionPoleVector (W : WeierstrassCurve K)
    (x y x₂ N D : K) : Fin 3 → K :=
  ![D * additionPoleA K W x x₂ N D,
    -N * (additionPoleA K W x x₂ N D - x * D ^ 2) - y * D ^ 3 -
      W.a₁ * additionPoleA K W x x₂ N D * D - W.a₃ * D ^ 3,
    D ^ 3]

private theorem additionPoleVector_eq_smul
    (W : WeierstrassCurve K) (x y x₂ N D : K) (hD : D ≠ 0) :
    additionPoleVector K W x y x₂ N D =
      D ^ 3 • ![W.toAffine.addX x x₂ (N / D),
        W.toAffine.addY x x₂ y (N / D), 1] := by
  ext i
  fin_cases i <;>
    simp [additionPoleVector, additionPoleA, Pi.smul_apply,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  all_goals field_simp
  all_goals ring

private theorem additionPoleVector_at_pole
    (W : WeierstrassCurve K) (x y x₂ N : K) :
    additionPoleVector K W x y x₂ N 0 = ![0, -N ^ 3, 0] := by
  ext i
  fin_cases i <;> simp [additionPoleVector, additionPoleA] <;> ring

private theorem additionPoleVector_nonzero
    (W : WeierstrassCurve K) (x y x₂ N D : K)
    (h : N ≠ 0 ∨ D ≠ 0) : additionPoleVector K W x y x₂ N D ≠ 0 := by
  intro hz
  rcases h with hN | hD
  · by_cases hD' : D = 0
    · subst D
      rw [additionPoleVector_at_pole] at hz
      have hY := congrArg (fun v : Fin 3 → K => v 1) hz
      change -N ^ 3 = 0 at hY
      exact hN (eq_zero_of_pow_eq_zero (neg_eq_zero.mp hY))
    · have hZ := congrArg (fun v : Fin 3 → K => v 2) hz
      change D ^ 3 = 0 at hZ
      exact hD' (eq_zero_of_pow_eq_zero hZ)
  · have hZ := congrArg (fun v : Fin 3 → K => v 2) hz
    change D ^ 3 = 0 at hZ
    exact hD (eq_zero_of_pow_eq_zero hZ)

private theorem embedding_add_eq_poleVector_of_den_ne
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x y x₂ y₂ N D : K)
    (h₁ : W.toAffine.Nonsingular x y)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hnotinv : ¬ (x = x₂ ∧ y = W.toAffine.negY x₂ y₂))
    (hD : D ≠ 0)
    (hslope : W.toAffine.slope x x₂ y y₂ = N / D) :
    weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (additionPoleVector K W x y x₂ N D)
        (additionPoleVector_nonzero K W x y x₂ N D (Or.inr hD)) := by
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [hslope]
  let v : Fin 3 → K := ![W.toAffine.addX x x₂ (N / D),
    W.toAffine.addY x x₂ y (N / D), 1]
  have hv : v ≠ 0 := by
    intro hz
    have hZ := congrArg (fun w : Fin 3 → K => w 2) hz
    simp [v] at hZ
  change Projectivization.mk K v hv =
    Projectivization.mk K (additionPoleVector K W x y x₂ N D) _
  symm
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨D ^ 3, (additionPoleVector_eq_smul K W x y x₂ N D hD).symm⟩

private theorem poleVector_represents_zero
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y x₂ N : K) (hN : N ≠ 0) :
    Projectivization.mk K (additionPoleVector K W x y x₂ N 0)
      (additionPoleVector_nonzero K W x y x₂ N 0 (Or.inl hN)) =
      weierstrassEmbedding K W 0 := by
  simp only [additionPoleVector_at_pole]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨-N ^ 3, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply]

private theorem continuous_projectivization_mk
    {X : Type*} [TopologicalSpace X]
    (v : X → Fin 3 → K) (hv : ∀ p, v p ≠ 0)
    (hc : Continuous v) :
    @Continuous X (Projectivization K (Fin 3 → K)) _
      (projectiveTopology K 2)
      (fun p => Projectivization.mk K (v p) (hv p)) := by
  let f : X → {w : Fin 3 → K // w ≠ 0} := fun p => ⟨v p, hv p⟩
  have hf : Continuous f := hc.subtype_mk _
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  change Continuous (fun p => Projectivization.mk K (f p).1 (f p).2)
  exact continuous_coinduced_rng.comp hf

private theorem additionPoleVector_continuous
    {X : Type*} [TopologicalSpace X]
    (W : WeierstrassCurve K) (x y N D : X → K) (x₂ : K)
    (hx : Continuous x) (hy : Continuous y)
    (hN : Continuous N) (hD : Continuous D) :
    Continuous (fun p => additionPoleVector K W (x p) (y p) x₂ (N p) (D p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [additionPoleVector, additionPoleA] <;> fun_prop

private theorem tangent_numerator_ne_zero_of_self_inverse
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (h : W.toAffine.Nonsingular x y)
    (hself : y = W.toAffine.negY x y) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y ≠ 0 := by
  rcases ((W.toAffine.nonsingular_iff' x y).mp h).2 with hx | hy
  · intro hn
    apply hx
    linear_combination -hn
  · exfalso
    apply hy
    rw [WeierstrassCurve.Affine.negY] at hself
    linear_combination hself

private theorem additionPoleChart_continuous
    (W : WeierstrassCurve K) (x₂ : K)
    (N D : K × K → K) (hN : Continuous N) (hD : Continuous D) :
    @Continuous
      {p : K × K // N p ≠ 0 ∨ D p ≠ 0}
      (Projectivization K (Fin 3 → K)) inferInstance
      (projectiveTopology K 2)
      (fun p => Projectivization.mk K
        (additionPoleVector K W p.1.1 p.1.2 x₂ (N p.1) (D p.1))
        (additionPoleVector_nonzero K W p.1.1 p.1.2 x₂
          (N p.1) (D p.1) p.2)) := by
  let U := {p : K × K // N p ≠ 0 ∨ D p ≠ 0}
  let v : U → Fin 3 → K := fun p =>
    additionPoleVector K W p.1.1 p.1.2 x₂ (N p.1) (D p.1)
  have hv : ∀ p : U, v p ≠ 0 := by
    intro p
    exact additionPoleVector_nonzero K W p.1.1 p.1.2 x₂ (N p.1) (D p.1) p.2
  have hvc : Continuous v :=
    additionPoleVector_continuous K W
      (fun p : U => p.1.1) (fun p : U => p.1.2)
      (N ∘ Subtype.val) (D ∘ Subtype.val) x₂
      (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)
      (hN.comp continuous_subtype_val) (hD.comp continuous_subtype_val)
  exact continuous_projectivization_mk K v hv hvc

private theorem affine_translation_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (N D : K × K → K) (hN : Continuous N) (hD : Continuous D)
    (hinvD : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      x = x₂ ∧ y = W.toAffine.negY x₂ y₂ → D (x, y) = 0)
    (hslope : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      D (x, y) ≠ 0 → W.toAffine.slope x x₂ y y₂ = N (x, y) / D (x, y))
    (hpole : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      N (x, y) ≠ 0 → D (x, y) = 0 →
        x = x₂ ∧ y = W.toAffine.negY x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | N xy.1 ≠ 0 ∨ D xy.1 ≠ 0} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} :=
    {xy | N xy.1 ≠ 0 ∨ D xy.1 ≠ 0}
  let f : U → {p : K × K // N p ≠ 0 ∨ D p ≠ 0} :=
    fun xy => ⟨xy.1.1, xy.2⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hchart : Continuous (fun xy : U => Projectivization.mk K
      (additionPoleVector K W xy.1.1.1 xy.1.1.2 x₂
        (N xy.1.1) (D xy.1.1))
      (additionPoleVector_nonzero K W xy.1.1.1 xy.1.1.2 x₂
        (N xy.1.1) (D xy.1.1) xy.2)) := by
    exact (additionPoleChart_continuous K W x₂ N D hN hD).comp hf
  have heq : (fun xy : U => weierstrassEmbedding K W
      (WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.1.2 xy.1.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) =
      (fun xy : U => Projectivization.mk K
        (additionPoleVector K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) (D xy.1.1))
        (additionPoleVector_nonzero K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) (D xy.1.1) xy.2)) := by
    funext xy
    by_cases hd : D xy.1.1 = 0
    · have hn : N xy.1.1 ≠ 0 := xy.2.resolve_right (by simpa using hd)
      obtain ⟨hx, hy⟩ := hpole xy.1.2 hn hd
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
      simpa only [hd] using
        (poleVector_represents_zero K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) hn).symm
    · have hnotinv : ¬ (xy.1.1.1 = x₂ ∧
          xy.1.1.2 = W.toAffine.negY x₂ y₂) := by
        intro hi
        exact hd (hinvD xy.1.2 hi)
      exact embedding_add_eq_poleVector_of_den_ne K W
        xy.1.1.1 xy.1.1.2 x₂ y₂ (N xy.1.1) (D xy.1.1)
        xy.1.2 h₂ hnotinv hd (hslope xy.1.2 hd)
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun xy : U => weierstrassEmbedding K W
    (WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.1.2 xy.1.2 +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
  rw [heq]
  exact hchart

private theorem affine_translation_secant_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | xy.1.2 - y₂ ≠ 0 ∨ xy.1.1 - x₂ ≠ 0} := by
  apply affine_translation_pole_continuousOn K W x₂ y₂ h₂
    (fun q => q.2 - y₂) (fun q => q.1 - x₂)
    (by fun_prop) (by fun_prop)
  · intro x y _ ⟨hx, _⟩
    simp [hx]
  · intro x y _ hd
    exact W.toAffine.slope_of_X_ne (sub_ne_zero.mp hd)
  · intro x y h hn hd
    exact secant_pole_is_inverse_point K W h.1 h₂.1 hd hn

private theorem affine_translation_tangent_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
          W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0 ∨
        xy.1.2 - W.toAffine.negY x₂ y₂ ≠ 0} := by
  apply affine_translation_pole_continuousOn K W x₂ y₂ h₂
    (fun q => q.1 ^ 2 + q.1 * x₂ + x₂ ^ 2 +
      W.a₂ * (q.1 + x₂) + W.a₄ - W.a₁ * q.2)
    (fun q => q.2 - W.toAffine.negY x₂ y₂)
    (by fun_prop) (by fun_prop)
  · intro x y _ ⟨_, hy⟩
    simp [hy]
  · intro x y h hd
    exact slope_eq_div_of_nonopposite K W h.1 h₂.1 hd
  · intro x y h hn hd
    exact tangent_pole_is_inverse_point K W h.1 h₂.1 hd hn

private theorem affine_translation_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let X := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  let S : Set X := {xy | xy.1.2 - y₂ ≠ 0 ∨ xy.1.1 - x₂ ≠ 0}
  let T : Set X := {xy | xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
      W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0 ∨
    xy.1.2 - W.toAffine.negY x₂ y₂ ≠ 0}
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hSopen : IsOpen S := by
    have hxc : Continuous (fun xy : X => xy.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hyc : Continuous (fun xy : X => xy.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact ((isOpen_ne (x := (0 : K))).preimage (hyc.sub continuous_const)).union
      ((isOpen_ne (x := (0 : K))).preimage (hxc.sub continuous_const))
  have hTopen : IsOpen T := by
    have hxc : Continuous (fun xy : X => xy.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hyc : Continuous (fun xy : X => xy.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hNc : Continuous (fun xy : X => xy.1.1 ^ 2 + xy.1.1 * x₂ +
        x₂ ^ 2 + W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2) := by
      fun_prop
    exact ((isOpen_ne (x := (0 : K))).preimage hNc).union
      ((isOpen_ne (x := (0 : K))).preimage (hyc.sub continuous_const))
  have hcover (xy : X) : xy ∈ S ∨ xy ∈ T := by
    by_cases hs : xy ∈ S
    · exact Or.inl hs
    · right
      have hy : xy.1.2 = y₂ := by
        have hn : ¬ (xy.1.2 - y₂ ≠ 0) := fun h => hs (Or.inl h)
        exact sub_eq_zero.mp (of_not_not hn)
      have hx : xy.1.1 = x₂ := by
        have hn : ¬ (xy.1.1 - x₂ ≠ 0) := fun h => hs (Or.inr h)
        exact sub_eq_zero.mp (of_not_not hn)
      by_cases hself : y₂ = W.toAffine.negY x₂ y₂
      · left
        have hn := tangent_numerator_ne_zero_of_self_inverse K W h₂ hself
        change xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
          W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0
        rw [hx, hy]
        convert hn using 1 <;> ring
      · right
        exact sub_ne_zero.mpr (hy.trans_ne hself)
  have hS := affine_translation_secant_pole_continuousOn K W x₂ y₂ h₂
  have hT := affine_translation_tangent_pole_continuousOn K W x₂ y₂ h₂
  apply continuous_iff_continuousAt.mpr
  intro xy
  rcases hcover xy with hs | ht
  · exact hS.continuousAt (hSopen.mem_nhds hs)
  · exact hT.continuousAt (hTopen.mem_nhds ht)

private theorem translation_continuousOn_affine_points
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn W.toAffine.Point W.toAffine.Point
      (pointTopology K W) (pointTopology K W)
      (fun Q => Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {Q | (weierstrassEmbedding K W Q).rep 2 ≠ 0} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let E := affinePointChartHomeomorph K W
  have hpair := affine_translation_continuous K W x₂ y₂ h₂
  have hcomp : Continuous (fun Q : {Q : W.toAffine.Point |
      (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
      WeierstrassCurve.Affine.Point.some
        (E.symm Q).1.1 (E.symm Q).1.2 (E.symm Q).2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) :=
    hpair.comp E.symm.continuous
  have heq : (fun Q : {Q : W.toAffine.Point |
      (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
      Q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      (fun Q => WeierstrassCurve.Affine.Point.some
        (E.symm Q).1.1 (E.symm Q).1.2 (E.symm Q).2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
    funext Q
    have hQ := congrArg Subtype.val (E.apply_symm_apply Q)
    exact congrArg
      (fun R : W.toAffine.Point => R +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hQ.symm
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun Q : {Q : W.toAffine.Point |
    (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
    Q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
  rw [heq]
  exact hcomp

private noncomputable def infinityAdditionVector
    (W : WeierstrassCurve K) (x₂ y₂ u v : K) : Fin 3 → K :=
  W.toProjective.addXYZ ![u, 1, v] ![x₂, y₂, 1]

private theorem infinityAdditionVector_at_zero
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    infinityAdditionVector K W x₂ y₂ 0 0 = ![x₂, y₂, 1] := by
  change W.toProjective.addXYZ ![(0 : K), 1, 0] ![x₂, y₂, 1] = _
  rw [W.toProjective.addXYZ_of_Z_eq_zero_left
    (W.toProjective.equation_zero) (by simp)]
  simp [Pi.smul_apply]

private theorem infinityAdditionVector_continuous
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    Continuous (fun uv : K × K =>
      infinityAdditionVector K W x₂ y₂ uv.1 uv.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [infinityAdditionVector,
    WeierstrassCurve.Projective.addXYZ,
    WeierstrassCurve.Projective.addX,
    WeierstrassCurve.Projective.addY,
    WeierstrassCurve.Projective.negY,
    WeierstrassCurve.Projective.negAddY,
    WeierstrassCurve.Projective.addZ,
    WeierstrassCurve.Projective.addU] <;> fun_prop

private theorem infinityAdditionVector_chart_continuous
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0}
      (Fin 3 → K)
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => infinityAdditionVector K W x₂ y₂
        (p.1.rep 0 / p.1.rep 1) (p.1.rep 2 / p.1.rep 1)) := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have h := (infinityAdditionVector_continuous K W x₂ y₂).comp
    ((projective_y_coord_continuous K 0).prodMk
      (projective_y_coord_continuous K 2))
  simpa only [Function.comp_def] using h

private theorem projective_y_normalization
    (p : Projectivization K (Fin 3 → K)) (hy : p.rep 1 ≠ 0) :
    Projectivization.mk K
        ![p.rep 0 / p.rep 1, 1, p.rep 2 / p.rep 1]
        (by
          intro hz
          have := congrArg (fun v : Fin 3 → K => v 1) hz
          simp at this) = p := by
  rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(p.rep 1)⁻¹, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply, div_eq_mul_inv, hy, mul_comm]

private theorem projectiveClass_eq_iff_mk
    (v w : Fin 3 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    (⟦v⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦w⟧ ↔
      Projectivization.mk K v hv = Projectivization.mk K w hw := by
  rw [Quotient.eq, Projectivization.mk_eq_mk_iff K v w hv hw]
  exact MulAction.mem_orbit_iff

private noncomputable def affinePointVector
    (W : WeierstrassCurve K) : W.toAffine.Point → Fin 3 → K
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

private theorem affinePointVector_nonzero
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    affinePointVector K W P ≠ 0 := by
  cases P with
  | zero =>
    intro h
    have := congrArg (fun v : Fin 3 → K => v 1) h
    simp [affinePointVector] at this
  | some x y hp =>
    intro h
    have := congrArg (fun v : Fin 3 → K => v 2) h
    simp [affinePointVector] at this

private theorem affinePointVector_embedding
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    Projectivization.mk K (affinePointVector K W P)
      (affinePointVector_nonzero K W P) = weierstrassEmbedding K W P := by
  cases P <;> rfl

private theorem affinePointVector_pointClass
    (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    (WeierstrassCurve.Projective.Point.fromAffine P).point =
      (⟦affinePointVector K W P⟧ :
        WeierstrassCurve.Projective.PointClass K) := by
  cases P <;> rfl

private theorem infinityAdditionVector_represents_sum
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (Q : W.toAffine.Point)
    (hy : (weierstrassEmbedding K W Q).rep 1 ≠ 0)
    (hsep : 1 ≠ y₂ *
      ((weierstrassEmbedding K W Q).rep 2 /
        (weierstrassEmbedding K W Q).rep 1))
    (hv : infinityAdditionVector K W x₂ y₂
      ((weierstrassEmbedding K W Q).rep 0 /
        (weierstrassEmbedding K W Q).rep 1)
      ((weierstrassEmbedding K W Q).rep 2 /
        (weierstrassEmbedding K W Q).rep 1) ≠ 0) :
    weierstrassEmbedding K W
      (Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K
        (infinityAdditionVector K W x₂ y₂
          ((weierstrassEmbedding K W Q).rep 0 /
            (weierstrassEmbedding K W Q).rep 1)
          ((weierstrassEmbedding K W Q).rep 2 /
            (weierstrassEmbedding K W Q).rep 1)) hv := by
  let p := weierstrassEmbedding K W Q
  let n : Fin 3 → K := ![p.rep 0 / p.rep 1, 1, p.rep 2 / p.rep 1]
  have hn0 : n ≠ 0 := by
    intro hz
    have := congrArg (fun v : Fin 3 → K => v 1) hz
    simp [n] at this
  have hnclass : (⟦n⟧ : WeierstrassCurve.Projective.PointClass K) =
      ⟦affinePointVector K W Q⟧ := by
    apply (projectiveClass_eq_iff_mk K n (affinePointVector K W Q)
      hn0 (affinePointVector_nonzero K W Q)).2
    exact (projective_y_normalization K p hy).trans
      (affinePointVector_embedding K W Q).symm
  have hnot : ¬ n ≈ ![x₂, y₂, 1] := by
    apply WeierstrassCurve.Projective.not_equiv_of_Y_ne
    simpa [n, p] using hsep
  let P : W.toAffine.Point := .some x₂ y₂ h₂
  have hQclass :
      (WeierstrassCurve.Projective.Point.fromAffine Q).point =
        (⟦n⟧ : WeierstrassCurve.Projective.PointClass K) := by
    rw [affinePointVector_pointClass K W Q]
    exact hnclass.symm
  have hPclass :
      (WeierstrassCurve.Projective.Point.fromAffine P).point =
        (⟦![x₂, y₂, 1]⟧ : WeierstrassCurve.Projective.PointClass K) := by
    rfl
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective
  have hadd : WeierstrassCurve.Projective.Point.fromAffine (Q + P) =
      WeierstrassCurve.Projective.Point.fromAffine Q +
        WeierstrassCurve.Projective.Point.fromAffine P := by
    change e.symm (Q + P) = e.symm Q + e.symm P
    exact map_add e.symm Q P
  have hclass :
      (WeierstrassCurve.Projective.Point.fromAffine (Q + P)).point =
        (⟦infinityAdditionVector K W x₂ y₂
          (p.rep 0 / p.rep 1) (p.rep 2 / p.rep 1)⟧ :
          WeierstrassCurve.Projective.PointClass K) := by
    rw [hadd, WeierstrassCurve.Projective.Point.add_point,
      hQclass, hPclass, WeierstrassCurve.Projective.addMap_eq,
      WeierstrassCurve.Projective.add_of_not_equiv hnot]
    rfl
  rw [affinePointVector_pointClass K W (Q + P)] at hclass
  have hmk := (projectiveClass_eq_iff_mk K
    (affinePointVector K W (Q + P))
    (infinityAdditionVector K W x₂ y₂
      (p.rep 0 / p.rep 1) (p.rep 2 / p.rep 1))
    (affinePointVector_nonzero K W (Q + P)) hv).1 hclass
  exact (affinePointVector_embedding K W (Q + P)).symm.trans hmk

private theorem embedding_zero_y_chart
    (W : WeierstrassCurve K) :
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 ≠ 0 ∧
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 0 /
      (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 = 0 ∧
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
      (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 = 0 := by
  change (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 ≠ 0 ∧
    (Projectivization.mk K ![(0 : K), 1, 0] _).rep 0 /
      (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 = 0 ∧
    (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 /
      (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K
    ![(0 : K), 1, 0] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 1) h
      simp at this)
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, u.ne_zero]

private theorem infinity_translation_continuousAt_zero
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousAt W.toAffine.Point W.toAffine.Point
      (pointTopology K W) (pointTopology K W)
      (fun Q => Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) 0 := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 1 ≠ 0}
  have hUopen : IsOpen U := projective_y_ne_zero_open K
  let f : U → Fin 3 → K := fun p =>
    infinityAdditionVector K W x₂ y₂
      (p.1.rep 0 / p.1.rep 1) (p.1.rep 2 / p.1.rep 1)
  have hf : Continuous f := infinityAdditionVector_chart_continuous K W x₂ y₂
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  let V : Set U := {p | y₂ * (p.1.rep 2 / p.1.rep 1) ≠ 1 ∧ f p 2 ≠ 0}
  have hVopen : IsOpen V := by
    have hleft : Continuous (fun p : U => y₂ * (p.1.rep 2 / p.1.rep 1)) :=
      continuous_const.mul (projective_y_coord_continuous K 2)
    have hright : Continuous (fun p : U => f p 2) :=
      (continuous_apply 2).comp hf
    exact ((isOpen_ne (x := (1 : K))).preimage hleft).inter
      ((isOpen_ne (x := (0 : K))).preimage hright)
  let T : Set W.toAffine.Point :=
    (weierstrassEmbedding K W) ⁻¹' (Subtype.val '' V)
  have hTopen : IsOpen T := by
    exact (hUopen.isOpenMap_subtype_val V hVopen).preimage continuous_induced_dom
  have hO : (0 : W.toAffine.Point) ∈ T := by
    have hz := embedding_zero_y_chart K W
    let p : U := ⟨weierstrassEmbedding K W (0 : W.toAffine.Point), hz.1⟩
    refine ⟨p, ?_, rfl⟩
    constructor
    · change y₂ *
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1) ≠ 1
      rw [hz.2.2]
      simpa using (zero_ne_one : (0 : K) ≠ 1)
    · change infinityAdditionVector K W x₂ y₂
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 0 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1)
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1) 2 ≠ 0
      rw [hz.2.1, hz.2.2, infinityAdditionVector_at_zero]
      simp
  let lift : T → U := fun q =>
    ⟨weierstrassEmbedding K W q.1, by
      obtain ⟨p, _, hp⟩ := q.2
      exact hp ▸ p.2⟩
  have hlift : Continuous lift := by
    apply Continuous.subtype_mk
    exact (show Continuous (weierstrassEmbedding K W) from
      continuous_induced_dom).comp continuous_subtype_val
  have hliftV (q : T) : lift q ∈ V := by
    obtain ⟨p, hp, hpeq⟩ := q.2
    have heq : lift q = p := Subtype.ext hpeq.symm
    rw [heq]
    exact hp
  have hfv : Continuous (fun q : T => f (lift q)) := hf.comp hlift
  have hv (q : T) : f (lift q) ≠ 0 := by
    intro hzero
    have hz := congrArg (fun w : Fin 3 → K => w 2) hzero
    exact (hliftV q).2 (by simpa using hz)
  have hchart : Continuous (fun q : T =>
      Projectivization.mk K (f (lift q)) (hv q)) :=
    continuous_projectivization_mk K _ hv hfv
  have heq (q : T) :
      weierstrassEmbedding K W
        (q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (f (lift q)) (hv q) := by
    apply infinityAdditionVector_represents_sum K W x₂ y₂ h₂ q.1
    · exact (lift q).2
    · exact (hliftV q).1.symm
  have hcont : ContinuousOn
      (fun Q : W.toAffine.Point =>
        Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) T := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun q : T => weierstrassEmbedding K W
      (q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
    simpa only [heq] using hchart
  exact hcont.continuousAt (hTopen.mem_nhds hO)

private theorem residue_negY
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x y : K} (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K])
    (hny : W.toAffine.negY x y ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
  let xi : 𝒪[K] := ⟨x, hx⟩
  let yi : 𝒪[K] := ⟨y, hy⟩
  let U := W.integralModel 𝒪[K]
  have heq : U.toAffine.negY xi yi =
      (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) := by
    apply Subtype.ext
    change -y - (algebraMap 𝒪[K] K U.a₁) * x -
      algebraMap 𝒪[K] K U.a₃ = -y - W.a₁ * x - W.a₃
    rw [show algebraMap 𝒪[K] K U.a₁ = W.a₁ from
        W.integralModel_a₁_eq 𝒪[K],
      show algebraMap 𝒪[K] K U.a₃ = W.a₃ from
        W.integralModel_a₃_eq 𝒪[K]]
  rw [← heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.negY xi yi) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.negY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] yi)
  simp [WeierstrassCurve.Affine.negY]

private theorem integral_slope_of_reduced_nonopposite_y
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hres : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) -
    (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d ≠ 0 := by
    have heq : IsLocalRing.residue 𝒪[K] d =
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
      rw [show IsLocalRing.residue 𝒪[K] d =
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
          IsLocalRing.residue 𝒪[K]
            (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
      rw [residue_negY K W hx₂ hy₂ hny]
    rw [heq]
    exact sub_ne_zero.mpr hres
  have hdu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).mp hrd
  have hdval : valuation K (y₁ - W.toAffine.negY x₂ y₂) = 1 := by
    have h := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hdu
    simpa [d] using h
  have hden : y₁ - W.toAffine.negY x₂ y₂ ≠ 0 := by
    intro heq
    have hzero : valuation K (y₁ - W.toAffine.negY x₂ y₂) = 0 := by rw [heq]; simp
    exact one_ne_zero (hdval.symm.trans hzero)
  have ha₁ : W.a₁ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    rw [← heq]
    exact U.a₁.property
  have ha₂ : W.a₂ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    rw [← heq]
    exact U.a₂.property
  have ha₄ : W.a₄ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₄ : K) = W.a₄ := W.integralModel_a₄_eq 𝒪[K]
    rw [← heq]
    exact U.a₄.property
  have hn : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
      W.a₄ - W.a₁ * y₁ ∈ 𝒪[K] := by
    exact sub_mem (add_mem (add_mem (add_mem
      (add_mem (pow_mem hx₁ _) (mul_mem hx₁ hx₂)) (pow_mem hx₂ _))
      (mul_mem ha₂ (add_mem hx₁ hx₂))) ha₄) (mul_mem ha₁ hy₁)
  rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hden]
  apply ((valuation K).mem_integer_iff _).2
  rw [map_div₀, hdval, div_one]
  exact hn

private theorem integral_slope_of_reduced_nonopposite
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hne : ¬ (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
      IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
          (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  by_cases hxres : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])
  · exact integral_slope_of_reduced_nonopposite_y K W hc₁ hc₂ hx₁ hy₁ hx₂ hy₂
      (fun hyres => hne ⟨hxres, hyres⟩)
  · exact integral_secant_slope_of_distinct_reduced_x K W hx₁ hy₁ hx₂ hy₂ hxres

private theorem slope_integral_of_addX_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ ℓ : K} (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hs : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K]) : ℓ ∈ 𝒪[K] := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let si : 𝒪[K] := ⟨W.toAffine.addX x₁ x₂ ℓ, hs⟩
  let a : 𝒪[K] := U.a₁
  let c : 𝒪[K] := -(U.a₂ + xi + xj + si)
  let p : Polynomial (𝒪[K]) :=
    Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c
  have hp : p.Monic := (Polynomial.isMonicOfDegree_add_add_two a c).monic
  have heval : Polynomial.aeval ℓ p = 0 := by
    have hxi : algebraMap 𝒪[K] K xi = x₁ := rfl
    have hxj : algebraMap 𝒪[K] K xj = x₂ := rfl
    have hsi : algebraMap 𝒪[K] K si = W.toAffine.addX x₁ x₂ ℓ := rfl
    have ha₁ : algebraMap 𝒪[K] K U.a₁ = W.a₁ :=
      W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : algebraMap 𝒪[K] K U.a₂ = W.a₂ :=
      W.integralModel_a₂_eq 𝒪[K]
    simp [p, a, c, hxi, hxj, hsi, ha₁, ha₂,
      WeierstrassCurve.Affine.addX]
    ring
  exact (Valuation.integer.integers (valuation K)).mem_of_integral
    ⟨p, hp, heval⟩

private theorem quotient_nonintegral_of_unit_numerator
    {n d : K} (hn : valuation K n = 1)
    (hd : valuation K d < 1) (hd0 : d ≠ 0) :
    n / d ∉ 𝒪[K] := by
  have hdpos : 0 < valuation K d := (valuation K).pos_iff.mpr hd0
  have hq : 1 < valuation K (n / d) := by
    rw [map_div₀, hn]
    exact (one_lt_div₀ hdpos).mpr hd
  exact not_le.mpr hq

private theorem smooth_add_of_nonintegral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K]) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  have hxsum : W.toAffine.addX x₁ x₂
      (W.toAffine.slope x₁ x₂ y₁ y₂) ∉ 𝒪[K] := by
    intro hsum
    exact hℓ (slope_integral_of_addX_integral K W hx₁ hx₂ hsum)
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simpa only [pointReduction, dif_neg hxsum, IsNonsingularReduced]

private theorem slope_nonintegral_of_equal_reduced_x_distinct_y
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K] := by
  have hxx : x₁ ≠ x₂ := by
    intro heq
    rcases W.toAffine.Y_eq_of_X_eq hc₁ hc₂ heq with hyy | hneg
    · exact hyr (by simpa [hyy])
    · exact hnotinv ⟨heq, hneg⟩
  let d : 𝒪[K] := (⟨x₁, hx₁⟩ : 𝒪[K]) - (⟨x₂, hx₂⟩ : 𝒪[K])
  let n : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) - (⟨y₂, hy₂⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d = 0 := by
    simpa [d, map_sub, sub_eq_zero] using hxr
  have hrn : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    simpa [n, map_sub, sub_ne_zero] using hyr
  have hdnu : ¬ IsUnit d := by
    intro hdu
    exact (IsLocalRing.residue_ne_zero_iff_isUnit d).mpr hdu hrd
  have hnunit : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hrn
  have hdval : valuation K (x₁ - x₂) < 1 := by
    have := (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hdnu
    simpa [d] using this
  have hnval : valuation K (y₁ - y₂) = 1 := by
    have := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnunit
    simpa [n] using this
  rw [W.toAffine.slope_of_X_ne hxx]
  exact quotient_nonintegral_of_unit_numerator K hnval hdval (sub_ne_zero.mpr hxx)

private theorem tangent_numerator_ne_zero_at_smooth_self_inverse
    {F : Type*} [Field F] (V : WeierstrassCurve F)
    {x y : F} (h : V.toAffine.Nonsingular x y)
    (hself : y = V.toAffine.negY x y) :
    3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ - V.a₁ * y ≠ 0 := by
  rcases ((V.toAffine.nonsingular_iff' x y).mp h).2 with hx | hy
  · intro hn
    apply hx
    linear_combination -hn
  · exfalso
    apply hy
    rw [WeierstrassCurve.Affine.negY] at hself
    linear_combination hself

private theorem smooth_add_of_equal_reduced_x_distinct_y
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  exact smooth_add_of_nonintegral_slope K W h₁ h₂ hx₁ hx₂ hnotinv
    (slope_nonintegral_of_equal_reduced_x_distinct_y K W
      h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hxr hyr hnotinv)

private theorem tangent_numerator_unit_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x y : K} (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])))
    (hself : IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]))) :
    valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = 1 := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x, hx⟩
  let yi : 𝒪[K] := ⟨y, hy⟩
  let n : 𝒪[K] := 3 * xi ^ 2 + 2 * U.a₂ * xi + U.a₄ - U.a₁ * yi
  have hnval : (n : K) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    change 3 * x ^ 2 + 2 * (algebraMap 𝒪[K] K U.a₂) * x +
      algebraMap 𝒪[K] K U.a₄ - (algebraMap 𝒪[K] K U.a₁) * y = _
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K],
      W.integralModel_a₄_eq 𝒪[K]]
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
  have hnred0 : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    rw [hnred]
    exact tangent_numerator_ne_zero_at_smooth_self_inverse
      (W.reduction 𝒪[K]) hs hself
  have hnu : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hnred0
  rw [← hnval]
  exact ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnu

private theorem chord_numerator_unit_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hself : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))) :
    valuation K (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) = 1 := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let n : 𝒪[K] := xi ^ 2 + xi * xj + xj ^ 2 +
    U.a₂ * (xi + xj) + U.a₄ - U.a₁ * yi
  have hnval : (n : K) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁ := by
    change x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      (algebraMap 𝒪[K] K U.a₂) * (x₁ + x₂) +
      algebraMap 𝒪[K] K U.a₄ - (algebraMap 𝒪[K] K U.a₁) * y₁ = _
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K],
      W.integralModel_a₄_eq 𝒪[K]]
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
    rw [← show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr]
    ring
  have hnred0 : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    rw [hnred]
    exact tangent_numerator_ne_zero_at_smooth_self_inverse
      (W.reduction 𝒪[K]) hs hself
  have hnu : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hnred0
  rw [← hnval]
  exact ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnu

private theorem slope_nonintegral_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K] := by
  let N : K := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
    W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
  let D : K := y₁ - W.toAffine.negY x₂ y₂
  have hself : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])) := by
    simpa only [hxr, hyr] using hopp
  have hNv : valuation K N = 1 :=
    chord_numerator_unit_of_smooth_self_inverse_reduction K W
      hx₁ hx₂ hy₁ hxr hs hself
  have hN0 : N ≠ 0 := by
    intro h
    simp [h] at hNv
  have hD0 : D ≠ 0 := by
    intro h
    exact hnotinv (tangent_pole_is_inverse_point K W hc₁ hc₂ h hN0)
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) -
    (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K])
  have hdr : IsLocalRing.residue 𝒪[K] d = 0 := by
    rw [show IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
        IsLocalRing.residue 𝒪[K]
          (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
    rw [residue_negY K W hx₂ hy₂ hny, hopp, sub_self]
  have hdnu : ¬ IsUnit d := by
    intro hdu
    exact (IsLocalRing.residue_ne_zero_iff_isUnit d).mpr hdu hdr
  have hDv : valuation K D < 1 := by
    have h := (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hdnu
    simpa [D, d] using h
  rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hD0]
  exact quotient_nonintegral_of_unit_numerator K hNv hDv hD0

private theorem smooth_add_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  exact smooth_add_of_nonintegral_slope K W h₁ h₂ hx₁ hx₂ hnotinv
    (slope_nonintegral_of_smooth_self_inverse_reduction K W
      h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hs hxr hyr hopp hnotinv)

private theorem residue_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.slope
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let yj : 𝒪[K] := ⟨y₂, hy₂⟩
  let li : 𝒪[K] := ⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩
  have hxx : x₁ ≠ x₂ := by
    intro h
    exact hxr (by simpa [h])
  have hcross : li * (xi - xj) = yi - yj := by
    apply Subtype.ext
    change W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂
    rw [W.toAffine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hcrossr := congrArg (IsLocalRing.residue 𝒪[K]) hcross
  have heq : IsLocalRing.residue 𝒪[K] li *
      (IsLocalRing.residue 𝒪[K] xi - IsLocalRing.residue 𝒪[K] xj) =
      IsLocalRing.residue 𝒪[K] yi - IsLocalRing.residue 𝒪[K] yj := by
    simpa only [map_mul, map_sub] using hcrossr
  rw [(W.reduction 𝒪[K]).toAffine.slope_of_X_ne hxr]
  apply (eq_div_iff (sub_ne_zero.mpr hxr)).mpr
  exact heq

private theorem add_coordinates_integral_of_slope_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hy₁ : y₁ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K]) :
    W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K] ∧
      W.toAffine.addY x₁ x₂ y₁ ℓ ∈ 𝒪[K] := by
  let U := W.integralModel 𝒪[K]
  have ha₁ : W.a₁ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₁_eq 𝒪[K]]
    exact U.a₁.property
  have ha₂ : W.a₂ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₂_eq 𝒪[K]]
    exact U.a₂.property
  have ha₃ : W.a₃ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₃_eq 𝒪[K]]
    exact U.a₃.property
  have hsx : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K] := by
    change ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂ ∈ 𝒪[K]
    exact sub_mem (sub_mem (sub_mem
      (add_mem (pow_mem hℓ _) (mul_mem ha₁ hℓ)) ha₂) hx₁) hx₂
  refine ⟨hsx, ?_⟩
  change -(ℓ * (W.toAffine.addX x₁ x₂ ℓ - x₁) + y₁) -
    W.a₁ * W.toAffine.addX x₁ x₂ ℓ - W.a₃ ∈ 𝒪[K]
  exact sub_mem (sub_mem (neg_mem
    (add_mem (mul_mem hℓ (sub_mem hsx hx₁)) hy₁))
    (mul_mem ha₁ hsx)) ha₃

private theorem residue_addX_of_integral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K])
    (hsx : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.addX
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨ℓ, hℓ⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let li : 𝒪[K] := ⟨ℓ, hℓ⟩
  have heq : (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]) =
      U.toAffine.addX xi xj li := by
    apply Subtype.ext
    change W.toAffine.addX x₁ x₂ ℓ =
      ℓ ^ 2 + (algebraMap 𝒪[K] K U.a₁) * ℓ -
        algebraMap 𝒪[K] K U.a₂ - x₁ - x₂
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K]]
    rfl
  rw [heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.addX xi xj li) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.addX
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] xj)
      (IsLocalRing.residue 𝒪[K] li)
  simp [WeierstrassCurve.Affine.addX]

private theorem residue_addY_of_integral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hy₁ : y₁ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K])
    (hsy : W.toAffine.addY x₁ x₂ y₁ ℓ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.addY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨ℓ, hℓ⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let li : 𝒪[K] := ⟨ℓ, hℓ⟩
  have heq : (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K]) =
      U.toAffine.addY xi xj yi li := by
    apply Subtype.ext
    have ha₁ : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    have ha₃ : (U.a₃ : K) = W.a₃ := W.integralModel_a₃_eq 𝒪[K]
    simp [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX, xi, xj, yi, li, ha₁, ha₂, ha₃]
  rw [heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.addY xi xj yi li) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.addY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] xj)
      (IsLocalRing.residue 𝒪[K] yi)
      (IsLocalRing.residue 𝒪[K] li)
  simp [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX]

private theorem smooth_add_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hℓ : ℓ ∈ 𝒪[K] :=
    integral_secant_slope_of_distinct_reduced_x K W hx₁ hy₁ hx₂ hy₂ hxr
  obtain ⟨hsx, hsy⟩ := add_coordinates_integral_of_slope_integral K W
    hx₁ hx₂ hy₁ hℓ
  have hresℓ := residue_slope_of_distinct_reduced_x K W
    hx₁ hy₁ hx₂ hy₂ hxr hℓ
  have hresx := residue_addX_of_integral_slope K W hx₁ hx₂ hℓ hsx
  have hresy := residue_addY_of_integral_slope K W hx₁ hx₂ hy₁ hℓ hsy
  have hbar : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K])) := by
    have hn := (W.reduction 𝒪[K]).toAffine.nonsingular_add
      hs₁ hs₂ (fun h => hxr h.1)
    rw [← hresℓ, ← hresx, ← hresy] at hn
    exact hn
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [pointReduction]
  rw [dif_pos hsx]
  exact hbar

private theorem residue_slope_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.slope
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let yj : 𝒪[K] := ⟨y₂, hy₂⟩
  let li : 𝒪[K] := ⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := yi - ⟨W.toAffine.negY x₂ y₂, hny⟩
  let n : 𝒪[K] := xi ^ 2 + xi * xj + xj ^ 2 +
    U.a₂ * (xi + xj) + U.a₄ - U.a₁ * yi
  have hdred : IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] yi -
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] xj)
          (IsLocalRing.residue 𝒪[K] yj) := by
    rw [show IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] yi -
        IsLocalRing.residue 𝒪[K]
          (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
    rw [residue_negY K W hx₂ hy₂ hny]
  have hd0 : y₁ - W.toAffine.negY x₂ y₂ ≠ 0 := by
    intro h
    have hd : d = 0 := Subtype.ext h
    have hzero : IsLocalRing.residue 𝒪[K] d = 0 := by rw [hd]; simp
    rw [hdred] at hzero
    exact hnotopp (sub_eq_zero.mp hzero)
  have hcross : li * d = n := by
    apply Subtype.ext
    have ha₁ : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    have ha₄ : (U.a₄ : K) = W.a₄ := W.integralModel_a₄_eq 𝒪[K]
    change W.toAffine.slope x₁ x₂ y₁ y₂ *
      (y₁ - W.toAffine.negY x₂ y₂) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
        (U.a₂ : K) * (x₁ + x₂) + U.a₄ - U.a₁ * y₁
    rw [ha₁, ha₂, ha₄]
    rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hd0]
    exact div_mul_cancel₀ _ hd0
  have hcrossr := congrArg (IsLocalRing.residue 𝒪[K]) hcross
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
    rw [← show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr]
    ring
  have hneg : (W.reduction 𝒪[K]).toAffine.negY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] yi) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] xj)
        (IsLocalRing.residue 𝒪[K] yj) := by
    rw [show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr,
      show IsLocalRing.residue 𝒪[K] yi =
        IsLocalRing.residue 𝒪[K] yj from hyr]
  have hselfne : IsLocalRing.residue 𝒪[K] yi ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] xi)
        (IsLocalRing.residue 𝒪[K] yi) := by
    rw [hneg]
    exact hnotopp
  rw [(W.reduction 𝒪[K]).toAffine.slope_of_Y_ne hxr hnotopp]
  apply (eq_div_iff (sub_ne_zero.mpr hselfne)).mpr
  have heq : IsLocalRing.residue 𝒪[K] li *
      (IsLocalRing.residue 𝒪[K] yi -
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] xi)
          (IsLocalRing.residue 𝒪[K] yi)) =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    rw [map_mul, hdred, hnred] at hcrossr
    rw [← hneg] at hcrossr
    exact hcrossr
  exact heq

private theorem smooth_add_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hℓ : ℓ ∈ 𝒪[K] :=
    integral_slope_of_reduced_nonopposite_y K W h₁.1 h₂.1
      hx₁ hy₁ hx₂ hy₂ hnotopp
  obtain ⟨hsx, hsy⟩ := add_coordinates_integral_of_slope_integral K W
    hx₁ hx₂ hy₁ hℓ
  have hresℓ := residue_slope_of_equal_reduced_point_nonselfinverse K W
    h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hxr hyr hnotopp hℓ
  have hresx := residue_addX_of_integral_slope K W hx₁ hx₂ hℓ hsx
  have hresy := residue_addY_of_integral_slope K W hx₁ hx₂ hy₁ hℓ hsy
  have hbar : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K])) := by
    have hn := (W.reduction 𝒪[K]).toAffine.nonsingular_add
      hs₁ hs₂ (fun h => hnotopp h.2)
    rw [← hresℓ, ← hresx, ← hresy] at hn
    exact hn
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [pointReduction]
  rw [dif_pos hsx]
  exact hbar

private theorem smooth_add_of_integral_inputs
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  by_cases hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])
  · by_cases hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])
    · by_cases hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
      · exact smooth_add_of_smooth_self_inverse_reduction K W
          h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hxr hyr hopp hnotinv
      · exact smooth_add_of_equal_reduced_point_nonselfinverse K W
          h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hyr hopp hnotinv
    · exact smooth_add_of_equal_reduced_x_distinct_y K W
        h₁ h₂ hx₁ hy₁ hx₂ hy₂ hxr hyr hnotinv
  · exact smooth_add_of_distinct_reduced_x K W
      h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hnotinv

private theorem infinityAdditionVector_integral_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (x₂ y₂ u v : K)
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hu : u ∈ 𝒪[K]) (hv : v ∈ 𝒪[K])
    (hur : IsLocalRing.residue 𝒪[K] (⟨u, hu⟩ : 𝒪[K]) = 0)
    (hvr : IsLocalRing.residue 𝒪[K] (⟨v, hv⟩ : 𝒪[K]) = 0) :
    ∃ f : Fin 3 → 𝒪[K],
      (∀ i, (f i : K) = infinityAdditionVector K W x₂ y₂ u v i) ∧
      (∀ i, IsLocalRing.residue 𝒪[K] (f i) =
        (![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1] :
          Fin 3 → 𝓀[K]) i) := by
  let U := W.integralModel 𝒪[K]
  let P : Fin 3 → 𝒪[K] := ![⟨u, hu⟩, 1, ⟨v, hv⟩]
  let Q : Fin 3 → 𝒪[K] := ![⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, 1]
  let f : Fin 3 → 𝒪[K] := U.toProjective.addXYZ P Q
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hmap := WeierstrassCurve.Projective.map_addXYZ
      (W' := U) (f := algebraMap 𝒪[K] K) (P := P) (Q := Q)
    have hmodel : U.map (algebraMap 𝒪[K] K) = W :=
      W.baseChange_integralModel_eq 𝒪[K]
    have hi := congrFun hmap i
    simpa [f, P, Q, infinityAdditionVector, hmodel] using hi.symm
  · intro i
    have hmap := WeierstrassCurve.Projective.map_addXYZ
      (W' := U) (f := IsLocalRing.residue 𝒪[K]) (P := P) (Q := Q)
    have hP : (IsLocalRing.residue 𝒪[K] ∘ P) =
        ![(0 : 𝓀[K]), 1, 0] := by
      ext j
      fin_cases j <;> simp [P, hur, hvr]
    have hQ : (IsLocalRing.residue 𝒪[K] ∘ Q) =
        ![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1] := by
      ext j
      fin_cases j <;> simp [Q]
    have heq : (U.map (IsLocalRing.residue 𝒪[K])).toProjective.Equation
        ![(0 : 𝓀[K]), 1, 0] :=
      (U.map (IsLocalRing.residue 𝒪[K])).toProjective.equation_zero
    have hzero := (U.map (IsLocalRing.residue 𝒪[K])).toProjective.addXYZ_of_Z_eq_zero_left
      (P := ![(0 : 𝓀[K]), 1, 0])
      (Q := ![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1])
      heq (by simp)
    have hi := congrFun hmap.symm i
    rw [hP, hQ, hzero] at hi
    simpa [Function.comp_apply, f, Pi.smul_apply] using hi

private theorem projective_integral_vector_affine_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic]
    (R : W.toAffine.Point) (f : Fin 3 → 𝒪[K])
    (hfz : IsLocalRing.residue 𝒪[K] (f 2) = 1)
    (hfnz : (fun i => (f i : K)) ≠ (0 : Fin 3 → K))
    (hmk : weierstrassEmbedding K W R =
      Projectivization.mk K (fun i => (f i : K)) hfnz) :
    ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
      R = .some x y h ∧
      ∃ (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (f 0) ∧
        IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (f 1) := by
  have hfunit : IsUnit (f 2) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (f 2)).mp (by
      rw [hfz]
      exact one_ne_zero)
  have hfv : valuation K (f 2 : K) = 1 :=
    ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hfunit
  have hf2 : (f 2 : K) ≠ 0 := by
    intro h
    simp [h] at hfv
  cases R with
  | zero =>
    change Projectivization.mk K ![(0 : K), 1, 0] _ =
      Projectivization.mk K (fun i => (f i : K)) hfnz at hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hmk
    have hz := congrArg (fun w : Fin 3 → K => w 2) ha
    have hy := congrArg (fun w : Fin 3 → K => w 1) ha
    change a * (f 2 : K) = 0 at hz
    change a * (f 1 : K) = 1 at hy
    have ha0 : a = 0 := (mul_eq_zero.mp hz).resolve_right hf2
    simp [ha0] at hy
  | some x y h =>
    change Projectivization.mk K ![x, y, 1] _ =
      Projectivization.mk K (fun i => (f i : K)) hfnz at hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hmk
    have hax := congrArg (fun w : Fin 3 → K => w 0) ha
    have hay := congrArg (fun w : Fin 3 → K => w 1) ha
    have haz := congrArg (fun w : Fin 3 → K => w 2) ha
    change a * (f 0 : K) = x at hax
    change a * (f 1 : K) = y at hay
    change a * (f 2 : K) = 1 at haz
    have hmx : x * (f 2 : K) = f 0 := by
      calc
        x * (f 2 : K) = (a * (f 0 : K)) * (f 2 : K) := by rw [hax]
        _ = (f 0 : K) * (a * (f 2 : K)) := by ring
        _ = f 0 := by rw [haz]; ring
    have hmy : y * (f 2 : K) = f 1 := by
      calc
        y * (f 2 : K) = (a * (f 1 : K)) * (f 2 : K) := by rw [hay]
        _ = (f 1 : K) * (a * (f 2 : K)) := by ring
        _ = f 1 := by rw [haz]; ring
    have hxi : x ∈ 𝒪[K] := by
      apply ((valuation K).mem_integer_iff x).2
      have heq := congrArg (valuation K) hmx
      rw [map_mul, hfv, mul_one] at heq
      rw [heq]
      exact (f 0).property
    have hyi : y ∈ 𝒪[K] := by
      apply ((valuation K).mem_integer_iff y).2
      have heq := congrArg (valuation K) hmy
      rw [map_mul, hfv, mul_one] at heq
      rw [heq]
      exact (f 1).property
    have hxred : IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (f 0) := by
      have heq : (⟨x, hxi⟩ : 𝒪[K]) * f 2 = f 0 := Subtype.ext hmx
      have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
      simpa [map_mul, hfz] using hr
    have hyred : IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (f 1) := by
      have heq : (⟨y, hyi⟩ : 𝒪[K]) * f 2 = f 1 := Subtype.ext hmy
      have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
      simpa [map_mul, hfz] using hr
    exact ⟨x, y, h, rfl, hxi, hyi, hxred, hyred⟩

private theorem embedding_some_y_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y : K) (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (weierstrassEmbedding K W (.some x y h)).rep 1 ≠ 0 ∧
      (weierstrassEmbedding K W (.some x y h)).rep 0 /
        (weierstrassEmbedding K W (.some x y h)).rep 1 = x / y ∧
      (weierstrassEmbedding K W (.some x y h)).rep 2 /
        (weierstrassEmbedding K W (.some x y h)).rep 1 = 1 / y := by
  obtain ⟨a, ha⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
      intro hz
      have := congrArg (fun v : Fin 3 → K => v 2) hz
      simp at this)
  change (Projectivization.mk K ![x, y, 1] _).rep 1 ≠ 0 ∧
    (Projectivization.mk K ![x, y, 1] _).rep 0 /
      (Projectivization.mk K ![x, y, 1] _).rep 1 = x / y ∧
    (Projectivization.mk K ![x, y, 1] _).rep 2 /
      (Projectivization.mk K ![x, y, 1] _).rep 1 = 1 / y
  rw [← ha]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, a.ne_zero, hy]
    <;> field_simp [a.ne_zero, hy]

private theorem add_nonintegral_left_integral_right_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∉ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K]) :
    ∃ (xs ys : K) (hs : W.toAffine.Nonsingular xs ys),
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          WeierstrassCurve.Affine.Point.some xs ys hs ∧
      ∃ (hxs : xs ∈ 𝒪[K]) (hys : ys ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨xs, hxs⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
        IsLocalRing.residue 𝒪[K] (⟨ys, hys⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]) := by
  obtain ⟨hy₁, hui, hvi, hur, hvr⟩ :=
    nonintegral_x_normalized_coordinates K W h₁.1 hx₁
  let u := x₁ / y₁
  let v := 1 / y₁
  obtain ⟨f, hfK, hfR⟩ := infinityAdditionVector_integral_reduction K W
    x₂ y₂ u v hx₂ hy₂ hui hvi hur hvr
  have hfz : IsLocalRing.residue 𝒪[K] (f 2) = 1 := by
    simpa using hfR 2
  have hfunit : IsUnit (f 2) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (f 2)).mp (by
      rw [hfz]
      exact one_ne_zero)
  have hf2 : (f 2 : K) ≠ 0 := by
    have hv := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hfunit
    intro h
    have hz : valuation K (f 2 : K) = 0 := by rw [h]; simp
    exact one_ne_zero (hv.symm.trans hz)
  have hfnz : (fun i => (f i : K)) ≠ (0 : Fin 3 → K) := by
    intro hz
    exact hf2 (by simpa using congrArg (fun g : Fin 3 → K => g 2) hz)
  have hp := embedding_some_y_coordinates K W x₁ y₁ h₁ hy₁
  have hsep : 1 ≠ y₂ * v := by
    intro h
    have heq : (1 : 𝒪[K]) = (⟨y₂, hy₂⟩ : 𝒪[K]) *
        (⟨v, hvi⟩ : 𝒪[K]) := Subtype.ext h
    have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
    rw [map_mul, hvr, mul_zero] at hr
    simpa using hr
  have hvec : infinityAdditionVector K W x₂ y₂ u v ≠ 0 := by
    intro hz
    apply hfnz
    funext i
    exact (hfK i).trans (congrFun hz i)
  have hsumvec := infinityAdditionVector_represents_sum K W x₂ y₂ h₂
    (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)
    hp.1
    (by simpa only [hp.2.2] using hsep)
    (by simpa only [hp.2.1, hp.2.2] using hvec)
  have hmk : weierstrassEmbedding K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (fun i => (f i : K)) hfnz := by
    simp only [hp.2.1, hp.2.2] at hsumvec
    calc
      _ = Projectivization.mk K
          (infinityAdditionVector K W x₂ y₂ u v) hvec := hsumvec
      _ = Projectivization.mk K (fun i => (f i : K)) hfnz := by
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨1, ?_⟩
        ext i
        simp [Pi.smul_apply, hfK i]
  obtain ⟨xs, ys, hs, heq, hxs, hys, hrx, hry⟩ :=
    projective_integral_vector_affine_coordinates K W _ f hfz hfnz hmk
  have hfx : IsLocalRing.residue 𝒪[K] (f 0) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) := by
    simpa using hfR 0
  have hfy : IsLocalRing.residue 𝒪[K] (f 1) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]) := by
    simpa using hfR 1
  exact ⟨xs, ys, hs, heq, hxs, hys, hrx.trans hfx, hry.trans hfy⟩

private theorem smooth_add_nonintegral_left_integral_right
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∉ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  obtain ⟨xs, ys, hs, heq, hxs, hys, hrx, hry⟩ :=
    add_nonintegral_left_integral_right_coordinates K W h₁ h₂ hx₁ hx₂ hy₂
  have hsred : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨xs, hxs⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨ys, hys⟩ : 𝒪[K])) := by
    rw [hrx, hry]
    exact hs₂
  rw [heq]
  simpa [pointReduction, hxs, IsNonsingularReduced] using hsred

private theorem smooth_reduction_add
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (P Q : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P))
    (hQ : IsNonsingularReduced K W (pointReduction K W Q)) :
    IsNonsingularReduced K W (pointReduction K W (P + Q)) := by
  cases P with
  | zero => simpa using hQ
  | some x y hx =>
    cases Q with
    | zero => simpa using hP
    | some x' y' hy =>
      by_cases hInv : x = x' ∧ y = W.toAffine.negY x' y'
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hInv.1 hInv.2]
        simp [pointReduction, IsNonsingularReduced]
      · by_cases hxi : x ∈ 𝒪[K]
        · by_cases hxj : x' ∈ 𝒪[K]
          · have hyi : y ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hx.1 hxi
            have hyj : y' ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hy.1 hxj
            have hsi : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxi, IsNonsingularReduced] using hP
            have hsj : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxj, IsNonsingularReduced] using hQ
            exact smooth_add_of_integral_inputs K W hx hy
              hxi hyi hxj hyj hsi hsj hInv
          · have hyi : y ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hx.1 hxi
            have hsi : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxi, IsNonsingularReduced] using hP
            have hswap := smooth_add_nonintegral_left_integral_right K W
              hy hx hxj hxi hyi hsi
            simpa only [add_comm] using hswap
        · by_cases hxj : x' ∈ 𝒪[K]
          · have hyj : y' ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hy.1 hxj
            have hsj : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxj, IsNonsingularReduced] using hQ
            exact smooth_add_nonintegral_left_integral_right K W
              hx hy hxi hxj hyj hsj
          · let yn := W.toAffine.negY x y
            have hn : W.toAffine.Nonsingular x yn :=
              (W.toAffine.nonsingular_neg x y).mpr hx
            let P : W.toAffine.Point := .some x y hx
            let Q : W.toAffine.Point := .some x' y' hy
            let R : W.toAffine.Point := P + Q
            have hneg : -P = .some x yn hn := by
              simp [P, yn, WeierstrassCurve.Affine.Point.neg_some]
            have hrecover : (.some x yn hn : W.toAffine.Point) + R = Q := by
              rw [← hneg]
              simp [R]
            cases hR : R with
            | zero =>
              have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy = 0 := by
                simpa [R, P, Q] using hR
              rw [hsum]
              simp [pointReduction, IsNonsingularReduced]
            | some xr yr hr =>
              by_cases hxr : xr ∈ 𝒪[K]
              · have hyr : yr ∈ 𝒪[K] :=
                  y_mem_integer_of_x_mem_integer K W hr.1 hxr
                obtain ⟨xs, ys, hs, heq, hxs, hys, _, _⟩ :=
                  add_nonintegral_left_integral_right_coordinates K W
                    hn hr hxi hxr hyr
                have hq : (.some x' y' hy : W.toAffine.Point) =
                    .some xs ys hs := by
                  calc
                    _ = (.some x yn hn : W.toAffine.Point) + R := hrecover.symm
                    _ = (.some x yn hn : W.toAffine.Point) + .some xr yr hr := by rw [hR]
                    _ = .some xs ys hs := heq
                have hxx : x' = xs := by
                  simpa using congrArg (fun p : W.toAffine.Point =>
                    match p with
                    | .zero => (0 : K)
                    | .some xx _ _ => xx) hq
                exact False.elim (hxj (hxx ▸ hxs))
              · have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy =
                    .some xr yr hr := by
                  simpa [R, P, Q] using hR
                rw [hsum]
                simp [pointReduction, hxr, IsNonsingularReduced]

private theorem smooth_reduction_of_good
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [(W.reduction 𝒪[K]).IsElliptic]
    (P : W.toAffine.Point) :
    IsNonsingularReduced K W (pointReduction K W P) := by
  cases h : pointReduction K W P with
  | none => simp [h, IsNonsingularReduced]
  | some xy =>
    change (W.reduction 𝒪[K]).toAffine.Nonsingular xy.1.1 xy.1.2
    exact ((W.reduction 𝒪[K]).toAffine.equation_iff_nonsingular).mp xy.2

/-- Exercise 7.6(b): the point set of a minimal Weierstrass model is compact
in its projective subspace topology, and translations are continuous. -/
theorem ex_7_6_b (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    @CompactSpace W.toAffine.Point (pointTopology K W) ∧
      ∀ P : W.toAffine.Point,
        @Continuous _ _ (pointTopology K W) (pointTopology K W)
          (fun Q : W.toAffine.Point => Q + P) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  refine ⟨weierstrassPoint_compact K W, ?_⟩
  intro P
  cases P with
  | zero =>
    change Continuous (fun Q : W.toAffine.Point => Q + (0 : W.toAffine.Point))
    simpa only [add_zero] using
      (continuous_id : Continuous (id : W.toAffine.Point → _))
  | some x y h =>
    letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
      projectiveTopology K 2
    apply continuous_iff_continuousAt.mpr
    intro Q
    cases Q with
    | zero =>
      exact infinity_translation_continuousAt_zero K W x y h
    | some x' y' h' =>
      have hopen : IsOpen
          {Q : W.toAffine.Point |
            (weierstrassEmbedding K W Q).rep 2 ≠ 0} :=
        (projective_z_ne_zero_open K).preimage
          (show Continuous (weierstrassEmbedding K W) from
            continuous_induced_dom)
      exact (translation_continuousOn_affine_points K W x y h).continuousAt
        (hopen.mem_nhds (embedding_some_xy K W x' y' h').1)

/-- Exercise 7.6(c): points with nonsingular reduction form an open subset
for the canonical projective topology. -/
theorem ex_7_6_c (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | IsNonsingularReduced K W (pointReduction K W P)} := by
  exact smooth_reduction_open_of_affine_branch K W
    (point_affine_branch_open K W)

/-- Exercise 7.6(d): the quotient by the subgroup of points with nonsingular
reduction is finite. The existence and closure of that concrete subgroup are
part of the conclusion. -/
theorem ex_7_6_d (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    ∃ E₀ : AddSubgroup W.toAffine.Point,
      (∀ P : W.toAffine.Point,
        P ∈ E₀ ↔ IsNonsingularReduced K W (pointReduction K W P)) ∧
      Finite (W.toAffine.Point ⧸ E₀) := by
  by_cases hgood : (W.reduction 𝒪[K]).IsElliptic
  · letI : (W.reduction 𝒪[K]).IsElliptic := hgood
    refine ⟨⊤, ?_, inferInstance⟩
    intro P
    simp [smooth_reduction_of_good K W P]
  ·
    let E₀ : AddSubgroup W.toAffine.Point := {
      carrier := {P | IsNonsingularReduced K W (pointReduction K W P)}
      zero_mem' := by simp [pointReduction, IsNonsingularReduced]
      add_mem' := by
        intro P Q hP hQ
        exact smooth_reduction_add K W P Q hP hQ
      neg_mem' := by
        intro P hP
        exact smooth_reduction_neg K W P hP }
    refine ⟨E₀, ?_, ?_⟩
    · intro P
      rfl
    · exact finite_quotient_of_open_smooth K W E₀
        (show @IsOpen W.toAffine.Point (pointTopology K W) (E₀ : Set _) from
          ex_7_6_c K W)
        (ex_7_6_b K W).2

#print axioms ex_7_6_a
#print axioms ex_7_6_b
#print axioms ex_7_6_c
#print axioms ex_7_6_d
end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P203
