import Common.PAdicHodge.EtalePhiModule

/-! Concrete cyclic coordinates for finite torsion modules over a DVR.
The maps below are needed to construct the torsion-dual Frobenius. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable (R : Type*) [CommRing R] (a : R)

abbrev PowerQuotient (n : ℕ) := R ⧸ Ideal.span {a ^ n}

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The linear map out of R/(a^n) specified by its value at one. -/
def powerQuotientLift (n : ℕ) (y : M) (hy : a ^ n • y = 0) :
    PowerQuotient R a n →ₗ[R] M :=
  Submodule.liftQSpanSingleton (a ^ n) (LinearMap.toSpanSingleton R M y) hy

@[simp] theorem powerQuotientLift_one (n : ℕ) (y : M) (hy : a ^ n • y = 0) :
    powerQuotientLift R a n y hy 1 = y := by
  change (1 : R) • y = y
  exact one_smul _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)

abbrev PowerCoordinates := ∀ i, PowerQuotient R a (e i)

def powerCoordinateGenerator (i : ι) : PowerCoordinates R a e := Pi.single i 1

theorem powerCoordinateGenerator_annihilated (i : ι) :
    a ^ e i • powerCoordinateGenerator R a e i = 0 := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [powerCoordinateGenerator, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply]
    rw [Algebra.smul_def, mul_one]
    change Ideal.Quotient.mk (Ideal.span {a ^ e i}) (a ^ e i) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  · simp [powerCoordinateGenerator, Pi.single_eq_of_ne h]

/-- Assemble the actual linear map from prescribed cyclic-generator images. -/
def powerCoordinatesLift (y : ι → M) (hy : ∀ i, a ^ e i • y i = 0) :
    PowerCoordinates R a e →ₗ[R] M :=
  ∑ i, (powerQuotientLift R a (e i) (y i) (hy i)).comp (LinearMap.proj i)

@[simp] theorem powerCoordinatesLift_generator (y : ι → M)
    (hy : ∀ i, a ^ e i • y i = 0) (i : ι) :
    powerCoordinatesLift R a e y hy (powerCoordinateGenerator R a e i) = y i := by
  simp only [powerCoordinatesLift, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp [powerCoordinateGenerator]
  · intro j _ hji
    simp [powerCoordinateGenerator, Pi.single_eq_of_ne hji]
  · simp

/-- Semilinear maps from these coordinates are determined on the actual
cyclic generators. -/
theorem powerCoordinates_ext {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {φ : R →+* S}
    {f g : PowerCoordinates R a e →ₛₗ[φ] N}
    (h : ∀ i, f (powerCoordinateGenerator R a e i) =
      g (powerCoordinateGenerator R a e i)) : f = g := by
  ext x
  have hx : x = ∑ i, Pi.single i (x i) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [hx, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
  have hi : Pi.single i (x i) = r • powerCoordinateGenerator R a e i := by
    rw [← hr]
    ext j
    by_cases hji : j = i
    · subst j
      simp [powerCoordinateGenerator, Algebra.smul_def]
    · simp [powerCoordinateGenerator, Pi.single_eq_of_ne hji]
  rw [hi, map_smulₛₗ, map_smulₛₗ, h]

section Frobenius
variable (φ : R →+* R) (ha : φ a = a)

/-- The specified Frobenius descends to the actual prime-power quotient. -/
def powerQuotientFrobenius (n : ℕ) :
    PowerQuotient R a n →ₛₗ[φ] PowerQuotient R a n :=
  (Ideal.span {a ^ n}).mapQ (Ideal.span {a ^ n}) φ.toSemilinearMap (by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change φ (a ^ n * r) ∈ Ideal.span {a ^ n}
    exact Ideal.mem_span_singleton.mpr ⟨φ r, by simp [ha]⟩)

@[simp] theorem powerQuotientFrobenius_one (n : ℕ) :
    powerQuotientFrobenius R a φ ha n 1 = 1 := by
  change Submodule.Quotient.mk (φ 1) = (1 : PowerQuotient R a n)
  rw [map_one]
  rfl

/-- Frobenius applied coordinatewise to the literal cyclic decomposition. -/
def powerCoordinatesFrobenius :
    PowerCoordinates R a e →ₛₗ[φ] PowerCoordinates R a e where
  toFun x i := powerQuotientFrobenius R a φ ha (e i) (x i)
  map_add' x y := by ext i; exact map_add _ _ _
  map_smul' r x := by
    ext i
    exact (powerQuotientFrobenius R a φ ha (e i)).map_smulₛₗ r (x i)

@[simp] theorem powerCoordinatesFrobenius_generator (i : ι) :
    powerCoordinatesFrobenius R a e φ ha (powerCoordinateGenerator R a e i) =
      powerCoordinateGenerator R a e i := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [powerCoordinatesFrobenius, powerCoordinateGenerator]
  · simp [powerCoordinatesFrobenius, powerCoordinateGenerator, Pi.single_eq_of_ne hji]
end Frobenius

end
end LeanNTBench.PAdicHodge
