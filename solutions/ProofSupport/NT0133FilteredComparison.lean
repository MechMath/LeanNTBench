import Common.PAdicHodge.PeriodComparison

/-! Proof support for the filtration component of NT-0133. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct

variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))
variable (FilB : ℤ → Submodule K B)

/-- Multiplication of period filtration pieces implies forward filtration
preservation for the canonical tensor comparison. -/
theorem comparison_preserves_of_mul
    (hmul : ∀ i j (a b : B), a ∈ FilB i → b ∈ FilB j → a * b ∈ FilB (i + j))
    (n : ℤ) (x : B ⊗[K] invariants (F := F) actB ρ)
    (hx : x ∈ sourceFiltration (F := F) actB ρ FilB n) :
    comparison (F := F) actB ρ x ∈ ambientFiltration (F := F) (V := V) FilB n := by
  let T := ambientFiltration (F := F) (V := V) FilB n
  have hsmul (i j : ℤ) (a : B) (ha : a ∈ FilB i)
      (y : B ⊗[F] V) (hy : y ∈ ambientFiltration (F := F) (V := V) FilB j) :
      a • y ∈ ambientFiltration (F := F) (V := V) FilB (i + j) := by
    unfold ambientFiltration at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, v, rfl⟩ := hz
      rw [TensorProduct.smul_tmul']
      apply Submodule.subset_span
      exact ⟨a * b, hmul i j a b ha hb, v, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => simpa only [smul_add] using (Submodule.span K _).add_mem hu hv
    | smul c z _ hz =>
      rw [smul_comm]
      exact (Submodule.span K _).smul_mem c hz
  let cmpK : (B ⊗[K] invariants (F := F) actB ρ) →ₗ[K] (B ⊗[F] V) :=
    (comparison (F := F) actB ρ).restrictScalars K
  have hsource : sourceFiltration (F := F) actB ρ FilB n ≤ T.comap cmpK := by
    unfold sourceFiltration
    refine iSup_le fun pq => Submodule.span_le.mpr ?_
    rintro z ⟨a, ha, d, hd, rfl⟩
    change comparison (F := F) actB ρ (a ⊗ₜ[K] d) ∈ T
    rw [comparison, LinearMap.liftBaseChange_tmul]
    change a • (d : B ⊗[F] V) ∈ T
    change (d : B ⊗[F] V) ∈ ambientFiltration (F := F) (V := V) FilB pq.1.2 at hd
    have hs := hsmul pq.1.1 pq.1.2 a ha d hd
    simpa only [pq.property] using hs
  exact hsource hx

end
end LeanNTBench.PAdicHodge.PeriodComparison
