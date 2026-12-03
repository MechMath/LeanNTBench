import Common.PAdicHodge.PowerQuotientCoordinates

/-! Actual cyclic presentations of finite torsion modules over a DVR.
This is used only to construct the torsion-dual Frobenius. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
universe u v
open scoped DirectSum
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (a : R) (ha : Irreducible a)
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

include ha in
/-- The existing PID structure theorem, specialized to powers of the
specified uniformizer and actual finite products of the corresponding quotients. -/
theorem exists_powerCoordinates_equiv (hM : Module.IsTorsion R M) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → ℕ),
      Nonempty (M ≃ₗ[R] PowerCoordinates R a e) := by
  classical
  obtain ⟨ι, hi, q, hq, e, ⟨c⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  letI := hi
  have hI (i : ι) : Ideal.span {(q i) ^ e i} = Ideal.span {a ^ e i} :=
    Ideal.span_singleton_eq_span_singleton.mpr
      ((show Associated (q i) a from
        IsDiscreteValuationRing.associated_of_irreducible R (hq i) ha).pow_pow)
  let d : (⨁ i, R ⧸ Ideal.span {(q i) ^ e i}) ≃ₗ[R]
      (⨁ i, PowerQuotient R a (e i)) :=
    DFinsupp.mapRange.linearEquiv (fun i => Submodule.quotEquivOfEq _ _ (hI i))
  exact ⟨ι, hi, e, ⟨c.trans (d.trans DFinsupp.linearEquivFunOnFintype)⟩⟩

end
end LeanNTBench.PAdicHodge
