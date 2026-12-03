import Common.ClassField.Modulation

/-! Functorial laws needed to assemble the concrete stabilizer abelianizations
into the covariant part of the fundamental-group modulation. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {H K L : Type*} [Group H] [Group K] [Group L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup L]

@[simp] theorem topAbelianizationMap_mk (f : H →* K) (hf : Continuous f) (x : H) :
    topAbelianizationMap f hf (QuotientGroup.mk x) = QuotientGroup.mk (f x) := rfl

@[simp] theorem topAbelianizationMap_id :
    topAbelianizationMap (MonoidHom.id H) continuous_id =
      MonoidHom.id (TopologicalAbelianization H) := by
  ext x
  rfl

theorem topAbelianizationMap_comp (f : H →* K) (hf : Continuous f)
    (g : K →* L) (hg : Continuous g) :
    topAbelianizationMap (g.comp f) (hg.comp hf) =
      (topAbelianizationMap g hg).comp (topAbelianizationMap f hf) := by
  ext x
  rfl

/-- Inner conjugation vanishes in the topological abelianization. This
ensures that changing a representative of a pointed orbit is harmless. -/
theorem topAbelianization_mk_conj (a b : H) :
    (QuotientGroup.mk (a * b * a⁻¹) : TopologicalAbelianization H) =
      QuotientGroup.mk b := by
  change (QuotientGroup.mk' ((commutator H).topologicalClosure))
      (a * b * a⁻¹) = _
  simp only [map_mul, map_inv]
  simp [mul_comm, mul_left_comm]

theorem topAbelianizationMap_continuous (f : H →* K) (hf : Continuous f) :
    Continuous (topAbelianizationMap f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp hf

theorem topAbelianizationLift_continuous {B : Type*} [CommGroup B]
    [TopologicalSpace B] [T1Space B] (f : H →* B) (hf : Continuous f) :
    Continuous (topAbelianizationLift f hf) := by
  apply (QuotientGroup.isQuotientMap_mk ((commutator H).topologicalClosure)).continuous_iff.mpr
  exact hf

/-- A continuous group equivalence with continuous inverse induces the
corresponding equivalence of topological abelianizations. -/
noncomputable def topAbelianizationEquiv (e : H ≃* K)
    (he : Continuous e) (he' : Continuous e.symm) :
    TopologicalAbelianization H ≃* TopologicalAbelianization K where
  toFun := topAbelianizationMap e.toMonoidHom he
  invFun := topAbelianizationMap e.symm.toMonoidHom he'
  left_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
  right_inv x := by
    induction x using Quotient.inductionOn with | h x =>
      simp only [topAbelianizationMap_mk, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
  map_mul' := (topAbelianizationMap e.toMonoidHom he).map_mul

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp] theorem orbitTopAbelianizationPush_self (U : Subgroup G) :
    orbitTopAbelianizationPush G U U le_rfl =
      MonoidHom.id (TopologicalAbelianization U) := by
  ext x
  rfl

theorem orbitTopAbelianizationPush_comp (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V) :
    (orbitTopAbelianizationPush G U V hVU).comp
        (orbitTopAbelianizationPush G V W hWV) =
      orbitTopAbelianizationPush G U W (hWV.trans hVU) := by
  ext x
  rfl

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
