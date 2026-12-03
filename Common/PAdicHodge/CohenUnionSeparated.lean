import Common.PAdicHodge.CohenUnionResidue

/-! Separation of the actual unramified Cohen ring for its p-adic filtration. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- Divisibility by p at the union already holds in the original finite ring:
the quotient lies in the smaller field and integrality reflects along its embedding. -/
theorem finiteToUnramifiedCohen_reflect_dvd (L : FiniteUnramifiedField O)
    (n : ℕ) (x : integralClosure O L.val)
    (hx : (p : unramifiedCohenRing O) ^ n ∣ finiteToUnramifiedCohen O L x) :
    (p : integralClosure O L.val) ^ n ∣ x := by
  obtain ⟨y, hy⟩ := hx
  let eL := cohenIntegerSubalgebraEquiv O L.val
  let eU := cohenIntegerSubalgebraEquiv O (maximalUnramifiedField O)
  have hp : (p : CohenAlgebraicClosure O) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have heq : (eU y : CohenAlgebraicClosure O) =
      (eL x : CohenAlgebraicClosure O) / (p : CohenAlgebraicClosure O) ^ n := by
    apply (eq_div_iff hp).mpr
    have h := congrArg (fun z => (eU z : CohenAlgebraicClosure O)) hy
    simpa [finiteToUnramifiedCohen, eU, eL, mul_comm] using h.symm
  let z : L.val := (x : L.val) / (p : L.val) ^ n
  have hz : IsIntegral O z := by
    apply (isIntegral_algHom_iff (L.val.val.restrictScalars O) L.val.val.injective).mp
    change IsIntegral O ((eL x : CohenAlgebraicClosure O) / (p : CohenAlgebraicClosure O) ^ n)
    rw [← heq]
    exact ((mem_cohenIntegerSubalgebra_iff O _ _).mp (eU y).2).2
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Subtype.ext
  symm
  change (p : L.val) ^ n * ((x : L.val) / (p : L.val) ^ n) = x
  exact mul_div_cancel₀ _ (pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

private theorem smodEq_primePow_zero_iff {R : Type*} [CommRing R] (a x : R) (n : ℕ) :
    x ≡ 0 [SMOD ((Ideal.span {a}) ^ n • ⊤ : Submodule R R)] ↔ a ^ n ∣ x := by
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- The actual union has zero intersection of the p-power ideals. -/
theorem unramifiedCohen_isHausdorff (D : CohenData p E O) :
    IsHausdorff (Ideal.span {(p : unramifiedCohenRing O)}) (unramifiedCohenRing O) := by
  constructor
  intro x hx
  obtain ⟨L, y, rfl⟩ := exists_finiteToUnramifiedCohen O x
  haveI := finiteCohen_isAdicComplete p E O L.val D L.2
  have hy : y = 0 := by
    apply IsHausdorff.haus' (I := Ideal.span {(p : integralClosure O L.val)})
    intro n
    have hdiv : (p : unramifiedCohenRing O) ^ n ∣ finiteToUnramifiedCohen O L y := by
      have h := hx n
      exact (smodEq_primePow_zero_iff _ _ n).mp h
    have hd := finiteToUnramifiedCohen_reflect_dvd p O L n y hdiv
    exact (smodEq_primePow_zero_iff _ _ n).mpr hd
  rw [hy, map_zero]

end
end LeanNTBench.PAdicHodge
