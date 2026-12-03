import Common.PAdicHodge.CyclotomicLog

/-! The concrete localization B_dR^+[1/t] and its integer-indexed filtration.
These definitions require only the constructed convergent cyclotomic logarithm.
They do not assume that B_dR^+ is a DVR or that t generates its maximal ideal.
Those structural theorems are not built into the statement interface. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]

/-- Invert the actual cyclotomic logarithm in the actual theta-adic completion. -/
abbrev cyclotomicDeRham := Localization.Away (cyclotomicPeriod p)

/-- The canonical map from B_dR^+ to its cyclotomic localization. -/
def toCyclotomicDeRham : ValuedFontaine.deRhamPlus ℂ_[p] p →+* cyclotomicDeRham p :=
  algebraMap _ _

/-- The canonical Q_p scalar map into B_dR^+[1/t]. -/
def padicToCyclotomicDeRham : ℚ_[p] →+* cyclotomicDeRham p :=
  (toCyclotomicDeRham p).comp (padicToDeRhamPlus p)

/-- The image of t as a unit, with inverse supplied by the localization. -/
def cyclotomicPeriodUnit : (cyclotomicDeRham p)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (cyclotomicPeriod p)).unit

@[simp]
theorem cyclotomicPeriodUnit_val :
    (cyclotomicPeriodUnit p : cyclotomicDeRham p) =
      toCyclotomicDeRham p (cyclotomicPeriod p) :=
  (IsLocalization.Away.algebraMap_isUnit (cyclotomicPeriod p)).unit_spec

/-- Multiplication by t^i on the image of B_dR^+, for every integer i. -/
def cyclotomicFiltrationMap (i : ℤ) :
    ValuedFontaine.deRhamPlus ℂ_[p] p →+ cyclotomicDeRham p where
  toFun b := ((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) * toCyclotomicDeRham p b
  map_zero' := by rw [(toCyclotomicDeRham p).map_zero, mul_zero]
  map_add' a b := by rw [(toCyclotomicDeRham p).map_add, mul_add]

/-- Fil^i B_dR = t^i B_dR^+, expressed as an actual image, without an
unproved injectivity or field instance in its definition. -/
def cyclotomicFiltration (i : ℤ) : AddSubgroup (cyclotomicDeRham p) :=
  (cyclotomicFiltrationMap p i).range

@[simp]
theorem mem_cyclotomicFiltration (i : ℤ) (x : cyclotomicDeRham p) :
    x ∈ cyclotomicFiltration p i ↔
      ∃ b : ValuedFontaine.deRhamPlus ℂ_[p] p,
        ((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) *
          toCyclotomicDeRham p b = x := Iff.rfl

/-- The scalar structure is induced by the constructed Q_p map. -/
instance cyclotomicDeRhamAlgebra : Algebra ℚ_[p] (cyclotomicDeRham p) :=
  (padicToCyclotomicDeRham p).toAlgebra

/-- The actual filtration as Q_p subspaces, suitable for tensor-product filtrations. -/
def cyclotomicFiltrationQp (i : ℤ) : Submodule ℚ_[p] (cyclotomicDeRham p) where
  __ := cyclotomicFiltration p i
  smul_mem' c x hx := by
    obtain ⟨b, rfl⟩ := (mem_cyclotomicFiltration p i x).mp hx
    apply (mem_cyclotomicFiltration p i _).mpr
    refine ⟨padicToDeRhamPlus p c * b, ?_⟩
    rw [(toCyclotomicDeRham p).map_mul, Algebra.smul_def]
    change (((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) : cyclotomicDeRham p) *
        (toCyclotomicDeRham p (padicToDeRhamPlus p c) * toCyclotomicDeRham p b) =
      toCyclotomicDeRham p (padicToDeRhamPlus p c) *
        ((((cyclotomicPeriodUnit p)^i : (cyclotomicDeRham p)ˣ) : cyclotomicDeRham p) * toCyclotomicDeRham p b)
    exact mul_left_comm _ _ _

/-- The defining t-power images form a decreasing filtration. -/
theorem cyclotomicFiltrationQp_succ_le (i : ℤ) :
    cyclotomicFiltrationQp p (i+1) ≤ cyclotomicFiltrationQp p i := by
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_cyclotomicFiltration p (i+1) x).mp hx
  apply (mem_cyclotomicFiltration p i _).mpr
  refine ⟨cyclotomicPeriod p * b, ?_⟩
  rw [(toCyclotomicDeRham p).map_mul, ← cyclotomicPeriodUnit_val]
  simp only [zpow_add, zpow_one, Units.val_mul]
  exact (mul_assoc _ _ _).symm

end
end LeanNTBench.PAdicHodge.Fontaine
