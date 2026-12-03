import Mathlib

namespace Neukirch_ANT_II_4_Ex1

namespace II_4_ex1

namespace Proof

open scoped Cardinal IntermediateField

theorem exists_large_simple_degree
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (hinf : ¬ FiniteDimensional K L) (n : ℕ) :
    ∃ x : L, n ≤ Module.finrank K K⟮x⟯ := by
  have hrank : (ℵ₀ : Cardinal) ≤ Module.rank K L := by
    have h : ¬ Module.rank K L < ℵ₀ := by
      simpa only [Module.rank_lt_aleph0_iff] using hinf
    exact le_of_not_gt h
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    (le_trans (show (n : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).le hrank)
  let F : IntermediateField K L := IntermediateField.adjoin K (Set.range v)
  haveI : Finite (Set.range v) := (Set.finite_range v).to_subtype
  haveI : FiniteDimensional K F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    exact Algebra.IsSeparable.isIntegral K x
  haveI : Algebra.IsSeparable K F := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable K L).mpr
    intro x hx
    exact Algebra.IsSeparable.isSeparable K x
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K F
  let w : Fin n → F := fun i => ⟨v i, IntermediateField.subset_adjoin K (Set.range v) (Set.mem_range_self i)⟩
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp F.val.toLinearMap
    simpa [w, Function.comp_def] using hv
  have hn : n ≤ Module.finrank K F := by
    simpa using hw.fintype_card_le_finrank
  refine ⟨(a : L), ?_⟩
  have heq : K⟮(a : L)⟯ = F := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg (IntermediateField.lift : IntermediateField K F → IntermediateField K L) ha
  rw [heq]
  exact hn

theorem krasner_local
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsSeparable K L] (x : L) :
    ∃ U : Set L, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, x ∈ K⟮y⟯ := by
  let C := AlgebraicClosure K
  letI : NontriviallyNormedField C := spectralNorm.nontriviallyNormedField K C
  letI : NormedAlgebra K C := spectralNorm.normedAlgebra K C
  let iL : L →ₐ[K] C := IsAlgClosed.lift
  algebraize [iL.toRingHom]
  letI : NormedAlgebra L C := spectralNorm.normedAlgebra' K L C
  have norm_iL (z : L) : ‖iL z‖ = ‖z‖ := norm_algebraMap' _ _
  let roots : Set C := (minpoly K (iL x)).rootSet C \ {iL x}
  have hroots : roots.Finite := ((minpoly K (iL x)).rootSet_finite C).diff
  let U : Set L := ⋂ z ∈ roots, iL ⁻¹' Metric.ball (iL x) (dist (iL x) z)
  have hU : IsOpen U := by
    apply hroots.isOpen_biInter
    intro z hz
    exact Metric.isOpen_ball.preimage (continuous_algebraMap L C)
  have hxU : x ∈ U := by
    simp only [U, Set.mem_iInter]
    intro z hz
    have hne : iL x ≠ z := by
      intro heq
      exact hz.2 (Set.mem_singleton_iff.mpr heq.symm)
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_self] using dist_pos.mpr hne
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  have hc : iL x ∈ K⟮iL y⟯ := by
    apply IsKrasner.krasner (K := K) (L := C)
      ((Algebra.IsSeparable.isSeparable K x).map _ iL.injective)
      (IsAlgClosed.splits _) ((Algebra.IsSeparable.isIntegral K y).map iL)
    intro z hz hne
    have hroot : z ∈ (minpoly K (iL x)).rootSet C :=
      (isConjRoot_iff_mem_minpoly_rootSet
        ((Algebra.IsSeparable.isSeparable K x).map _ iL.injective).isIntegral).mp hz
    have hzroots : z ∈ roots := ⟨hroot, by simpa only [Set.mem_singleton_iff] using hne.symm⟩
    have hdist : dist (iL x) (iL y) < dist (iL x) z := by
      have hh := (Set.mem_iInter.mp (Set.mem_iInter.mp hy z) hzroots)
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_comm (iL y) (iL x)] using hh
    simpa only [dist_eq_norm] using hdist
  simpa [← Set.image_singleton, ← IntermediateField.adjoin_map] using hc

theorem isOpen_degree_ge
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsSeparable K L] (n : ℕ) :
    IsOpen {x : L | n ≤ Module.finrank K K⟮x⟯} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hUgen⟩ := krasner_local K L x
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy
  haveI : FiniteDimensional K K⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral K y)
  have hle : K⟮x⟯ ≤ K⟮y⟯ := IntermediateField.adjoin_simple_le_iff.mpr (hUgen y hy)
  exact hx.trans (IntermediateField.finrank_le_of_le_right hle)

theorem isClosed_degree_le
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsSeparable K L] (n : ℕ) :
    IsClosed {x : L | Module.finrank K K⟮x⟯ ≤ n} := by
  rw [← isOpen_compl_iff]
  convert isOpen_degree_ge K L (n + 1) using 1
  ext x
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Nat.lt_iff_add_one_le, not_le]

theorem exists_large_degree_near
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsSeparable K L] (hinf : ¬ FiniteDimensional K L)
    (n : ℕ) (x : L) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : L, y ∈ Metric.ball x ε ∧ n < Module.finrank K K⟮y⟯ := by
  by_cases hx : n < Module.finrank K K⟮x⟯
  · exact ⟨x, Metric.mem_ball.mpr (by simpa using hε), hx⟩
  have hx' : Module.finrank K K⟮x⟯ ≤ n := Nat.le_of_not_gt hx
  obtain ⟨z, hz⟩ := exists_large_simple_degree K L hinf ((n + 1) * (n + 1) + 1)
  have hnorm : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt K (div_pos hε hnorm)
  have ha : a ≠ 0 := norm_pos_iff.mp ha0
  let y : L := x + algebraMap K L a * z
  refine ⟨y, ?_, ?_⟩
  · have hdist : dist y x = ‖a‖ * ‖z‖ := by
      simp [y, dist_eq_norm, norm_mul, add_sub_cancel_left]
    rw [Metric.mem_ball, hdist]
    calc
      ‖a‖ * ‖z‖ ≤ ‖a‖ * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg a)
      _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := mul_lt_mul_of_pos_right haε hnorm
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hnorm)
  · by_contra hy
    have hy' : Module.finrank K K⟮y⟯ ≤ n := Nat.le_of_not_gt hy
    haveI : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral K x)
    haveI : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral K y)
    have hfield : z ∈ K⟮x⟯ ⊔ K⟮y⟯ := by
      let F : IntermediateField K L := K⟮x⟯ ⊔ K⟮y⟯
      have hmemx : x ∈ F := (le_sup_left : K⟮x⟯ ≤ F) (IntermediateField.mem_adjoin_simple_self K x)
      have hmemy : y ∈ F := (le_sup_right : K⟮y⟯ ≤ F) (IntermediateField.mem_adjoin_simple_self K y)
      have hmem : (algebraMap K L a)⁻¹ * (y - x) ∈ F :=
        F.mul_mem (F.inv_mem (F.algebraMap_mem a)) (F.sub_mem hmemy hmemx)
      convert hmem using 1
      dsimp [y]
      simp only [add_sub_cancel_left]
      rw [← mul_assoc, inv_mul_cancel₀ ((map_ne_zero (algebraMap K L)).mpr ha), one_mul]
    have hle : K⟮z⟯ ≤ K⟮x⟯ ⊔ K⟮y⟯ := IntermediateField.adjoin_simple_le_iff.mpr hfield
    have hdim := (IntermediateField.finrank_le_of_le_right hle).trans
      (IntermediateField.finrank_sup_le K⟮x⟯ K⟮y⟯)
    have hmul : Module.finrank K K⟮x⟯ * Module.finrank K K⟮y⟯ ≤ n * n := Nat.mul_le_mul hx' hy'
    have hstrict : n * n < (n + 1) * (n + 1) + 1 := by nlinarith
    omega

theorem degree_le_empty_interior
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsSeparable K L] (hinf : ¬ FiniteDimensional K L) (n : ℕ) :
    interior {x : L | Module.finrank K K⟮x⟯ ≤ n} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨y, hy, hdeg⟩ := exists_large_degree_near K L hinf n x ε hε
  have hy' : Module.finrank K K⟮y⟯ ≤ n :=
    (show interior {x : L | Module.finrank K K⟮x⟯ ≤ n} ⊆
      {x : L | Module.finrank K K⟮x⟯ ≤ n} from interior_subset) (hball hy)
  exact (Nat.not_le.mpr hdeg) hy'

theorem not_complete
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    (hsep : Algebra.IsSeparable K L) (hinf : ¬ FiniteDimensional K L) :
    ¬ CompleteSpace L := by
  letI := hsep
  intro hcomplete
  letI := hcomplete
  have hcover : (⋃ n : ℕ, {x : L | Module.finrank K K⟮x⟯ ≤ n}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨Module.finrank K K⟮x⟯, le_refl _⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n : ℕ => isClosed_degree_le K L n) hcover
  rw [degree_le_empty_interior K L hinf n] at hn
  exact hn.ne_empty rfl


end Proof

theorem statement
    (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    (hsep : Algebra.IsSeparable K L)
    (hinf : ¬ FiniteDimensional K L) :
    ¬ CompleteSpace L :=
  Proof.not_complete K L hsep hinf

end II_4_ex1

end Neukirch_ANT_II_4_Ex1
