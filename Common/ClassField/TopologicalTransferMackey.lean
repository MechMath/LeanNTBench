import Common.ClassField.TransferMackey
import Common.ClassField.TransferLaws

/-! Descent of the Mackey transfer formula through closed commutator
subgroups, for the actual topological abelianizations. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open LeanNTBench.LocalField
open scoped BigOperators
variable {K B : Type*} [Group K] [CommGroup B]
  [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace B] [IsTopologicalGroup B] [T1Space B]

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem mem_cosetStabilizer_iff (J H : Subgroup K) (q : K ⧸ J) (h : H) :
    h ∈ MulAction.stabilizer H q ↔ q.out⁻¹ * (h : K) * q.out ∈ J := by
  constructor
  · intro hh
    exact (cosetStabilizerConjugation J H q ⟨h, hh⟩).2
  · intro hh
    change h • q = q
    have he : (QuotientGroup.mk q.out : K ⧸ J) =
        QuotientGroup.mk ((h : K) * q.out) :=
      QuotientGroup.eq.mpr (by simpa only [mul_assoc] using hh)
    calc
      h • q = h • (QuotientGroup.mk q.out : K ⧸ J) :=
        congrArg (h • ·) (Quotient.out_eq' q).symm
      _ = QuotientGroup.mk ((h : K) * q.out) := rfl
      _ = QuotientGroup.mk q.out := he.symm
      _ = q := Quotient.out_eq' q

theorem cosetStabilizer_isOpen (J H : Subgroup K) (hJ : IsOpen (J : Set K))
    (q : K ⧸ J) : IsOpen (MulAction.stabilizer H q : Set H) := by
  have he : (MulAction.stabilizer H q : Set H) =
      (fun h : H => q.out⁻¹ * (h : K) * q.out) ⁻¹' (J : Set K) := by
    ext h
    exact mem_cosetStabilizer_iff J H q h
  rw [he]
  exact hJ.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem cosetStabilizerConjugation_continuous (J H : Subgroup K) (q : K ⧸ J) :
    Continuous (cosetStabilizerConjugation J H q) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
    continuous_const

/-- The group-level orbit formula descends to continuous abelianizations.
This is the topological transfer identity underlying Mackey base change. -/
theorem topAbelianization_transfer_mackey (J H : Subgroup K) [J.FiniteIndex]
    (hJ : IsOpen (J : Set K)) (φ : J →* B) (hφ : Continuous φ) :
    letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
    (topAbelianizationLift (MonoidHom.transfer φ) (continuous_transfer J hJ φ hφ)).comp
        (topAbelianizationMap H.subtype continuous_subtype_val) =
      ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
        topAbelianizationLift
          (MonoidHom.transfer (φ.comp (cosetStabilizerConjugation J H o.out)))
          (continuous_transfer _ (cosetStabilizer_isOpen J H hJ o.out) _
            (hφ.comp (cosetStabilizerConjugation_continuous J H o.out))) := by
  classical
  letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
  apply MonoidHom.ext
  intro a
  induction a using Quotient.inductionOn with | h a =>
    simp only [MonoidHom.comp_apply, MonoidHom.finset_prod_apply]
    exact transfer_mackey_orbits J H φ a

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
