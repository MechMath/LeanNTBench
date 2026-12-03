import Common.PAdicHodge.CohenUnionSeparated
import Common.PAdicHodge.FiniteCohenResidue

/-! The finite unramified residue fields embed in the actual residue quotient
of the maximal unramified Cohen ring. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- A finite integral element divisible by p in the union was already
divisible by p at its finite level. -/
theorem finiteToUnramifiedCohen_reflect_p (L : FiniteUnramifiedField O)
    (x : integralClosure O L.val)
    (hx : (p : unramifiedCohenRing O) ∣ finiteToUnramifiedCohen O L x) :
    (p : integralClosure O L.val) ∣ x := by
  simpa using finiteToUnramifiedCohen_reflect_dvd p O L 1 x (by simpa using hx)

/-- The actual map from a finite residue algebra to the residue of the
maximal unramified Cohen ring. -/
def finiteCohenResidueToUnion (L : FiniteUnramifiedField O) :
    finiteCohenResidueAlgebra O L.val →+*
      (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  let j := finiteToUnramifiedCohen O L
  let I : Ideal (unramifiedCohenRing O) := Ideal.span {(p : unramifiedCohenRing O)}
  have hmap : ((IsLocalRing.maximalIdeal O).map
      (algebraMap O (integralClosure O L.val))).map j.toRingHom = I := by
    simp [D.maximalIdeal_eq, I, Ideal.map_span]
  exact Ideal.quotientMap I j.toRingHom (Ideal.map_le_iff_le_comap.mp hmap.le)

/-- The finite residue algebra remains faithful in the residue of the
maximal unramified Cohen ring. -/
theorem finiteCohenResidueToUnion_injective (L : FiniteUnramifiedField O) :
    Function.Injective (finiteCohenResidueToUnion p E O D L) := by
  let j := finiteToUnramifiedCohen O L
  let I : Ideal (unramifiedCohenRing O) := Ideal.span {(p : unramifiedCohenRing O)}
  let J : Ideal (integralClosure O L.val) :=
    (IsLocalRing.maximalIdeal O).map (algebraMap O (integralClosure O L.val))
  have hmap : J.map j.toRingHom = I := by
    simp [J, D.maximalIdeal_eq, I, Ideal.map_span]
  have hreflect : I.comap j.toRingHom ≤ J := by
    intro x hx
    change j x ∈ I at hx
    change x ∈ (IsLocalRing.maximalIdeal O).map
      (algebraMap O (integralClosure O L.val))
    rw [D.maximalIdeal_eq]
    simp only [Ideal.map_span, Set.image_singleton, map_natCast] at ⊢
    rw [Ideal.mem_span_singleton]
    apply finiteToUnramifiedCohen_reflect_p p O L x
    exact (Ideal.mem_span_singleton.mp hx)
  unfold finiteCohenResidueToUnion
  exact Ideal.quotientMap_injective' hreflect

/-- Every class in the union residue is already represented at a finite
unramified level. -/
theorem exists_finiteCohenResidueToUnion
    (a : unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) :
    ∃ (L : FiniteUnramifiedField O) (b : finiteCohenResidueAlgebra O L.val),
      finiteCohenResidueToUnion p E O D L b = a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨L, y, hy⟩ := exists_finiteToUnramifiedCohen O x
  refine ⟨L, Ideal.Quotient.mk _ y, ?_⟩
  change Ideal.Quotient.mk _ (finiteToUnramifiedCohen O L y) = _
  rw [hy]

/-- The residue quotient of the actual maximal unramified Cohen ring is a
field, because it is the directed union of finite residue fields. -/
theorem unramifiedCohenResidue_isField (D : CohenData p E O) :
    IsField (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  let L₀ : FiniteUnramifiedField O := ⟨⊥, isFiniteUnramified_bot O⟩
  letI : Field (finiteCohenResidueAlgebra O L₀.val) :=
    finiteCohenResidueFieldStructure p E O L₀.val D L₀.2
  have h₀ := finiteCohenResidueToUnion_injective p E O D L₀
  refine ⟨⟨(finiteCohenResidueToUnion p E O D L₀) 0,
    (finiteCohenResidueToUnion p E O D L₀) 1, ?_⟩,
    mul_comm, ?_⟩
  · intro h
    exact zero_ne_one (h₀ (by simpa using h))
  · intro a ha
    obtain ⟨L, b, rfl⟩ := exists_finiteCohenResidueToUnion p E O D a
    letI : Field (finiteCohenResidueAlgebra O L.val) :=
      finiteCohenResidueFieldStructure p E O L.val D L.2
    have hb : b ≠ 0 := by
      intro hb
      exact ha (by simp [hb])
    refine ⟨(finiteCohenResidueToUnion p E O D L) (b⁻¹), ?_⟩
    rw [← map_mul, mul_inv_cancel₀ hb, map_one]

/-- The actual maximal residue quotient is an algebra over the base
residue field. -/
@[reducible] def unramifiedCohenResidueAlgebra :
    Algebra (IsLocalRing.ResidueField O)
      (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  have h : IsLocalRing.maximalIdeal O ≤
      (Ideal.span {(p : unramifiedCohenRing O)}).comap
        (algebraMap O (unramifiedCohenRing O)) := by
    rw [← Ideal.map_le_iff_le_comap, D.maximalIdeal_eq]
    simp [Ideal.map_span]
  exact Ideal.Quotient.algebraQuotientOfLEComap h

/-- The finite-to-union residue map respects the base residue field. -/
def finiteCohenResidueToUnionAlg (L : FiniteUnramifiedField O) :
    letI := unramifiedCohenResidueAlgebra p E O D
    finiteCohenResidueAlgebra O L.val →ₐ[IsLocalRing.ResidueField O]
      (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  letI := unramifiedCohenResidueAlgebra p E O D
  let f := finiteCohenResidueToUnion p E O D L
  refine { f with commutes' := ?_ }
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk _
      (finiteToUnramifiedCohen O L (algebraMap O (integralClosure O L.val) a)) =
    Ideal.Quotient.mk _ (algebraMap O (unramifiedCohenRing O) a)
  rw [(finiteToUnramifiedCohen O L).commutes]

/-- The maximal unramified residue extension is algebraic and separable
over the actual base residue field. -/
theorem unramifiedCohenResidue_isSeparable (D : CohenData p E O) :
    letI := (unramifiedCohenResidue_isField p E O D).toField
    letI := unramifiedCohenResidueAlgebra p E O D
    Algebra.IsSeparable (IsLocalRing.ResidueField O)
      (unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}) := by
  letI := (unramifiedCohenResidue_isField p E O D).toField
  letI := unramifiedCohenResidueAlgebra p E O D
  refine ⟨fun a => ?_⟩
  obtain ⟨L, b, rfl⟩ := exists_finiteCohenResidueToUnion p E O D a
  letI : Field (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidueFieldStructure p E O L.val D L.2
  haveI : Algebra.IsSeparable (IsLocalRing.ResidueField O)
      (finiteCohenResidueAlgebra O L.val) :=
    finiteCohenResidue_separable p E O L.val D L.2
  exact (Algebra.IsSeparable.isSeparable _ b).map
    (finiteCohenResidueToUnionAlg p E O D L)
      (finiteCohenResidueToUnion_injective p E O D L)

end
end LeanNTBench.PAdicHodge
