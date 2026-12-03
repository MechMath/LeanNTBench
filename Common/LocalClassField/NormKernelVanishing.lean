/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/NormKernelVanishing.lean for Mathlib v4.29.1.
-/
import Common.LocalClassField.TateBoundary
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! The finite-cyclic calculation converts vanishing of Tate degree -1 into
an explicit equation in the coefficient representation. -/

set_option autoImplicit false

namespace LeanNTBench.LocalClassField

noncomputable section

open CategoryTheory

/-- A specified generator supplies the cyclic group instance. -/
private theorem isCyclic_of_generator {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact hg x

/-- Vanishing of the actual degree -1 Tate homology says that every norm-zero
element is a difference by the chosen cyclic generator. -/
theorem normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
    {G : Type} [CommGroup G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateHMinusOne A g)) :
    ∀ x : A.V, A.norm.hom x = 0 →
      ∃ y : A.V, A.ρ g y - y = x := by
  let : IsCyclic G := isCyclic_of_generator g hg
  have hH1 : Limits.IsZero (groupCohomology.H1 A) :=
    Limits.IsZero.of_iso hzero
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by simp))
  let : Subsingleton (groupCohomology.H1 A) :=
    ModuleCat.subsingleton_of_isZero hH1
  intro x hx
  let : Module ℤ A.V := A.hV2
  let x' : LinearMap.ker A.norm.hom.toLinearMap := ⟨x, hx⟩
  have hclass :
      Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg 1 (by simp) x' = 0 :=
    Subsingleton.elim _ _
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g hg 1 (by simp) x').1 hclass with ⟨y, hy⟩
  exact ⟨y, by simpa [Rep.sub_hom] using hy⟩

attribute [local instance] IsCyclic.commGroup in
/-- Hilbert 90 gives vanishing of the actual degree -1 Tate object for
the units of a finite cyclic field extension. -/
theorem fieldUnitsTateHMinusOne_isZero
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    (g : L ≃ₐ[K] L) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Limits.IsZero (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) := by
  let e := Rep.FiniteCyclicGroup.groupCohomologyIsoOdd
    (Rep.ofAlgebraAutOnUnits K L) g
    hg 1 (by simp)
  have hzero : Limits.IsZero (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
    ModuleCat.isZero_of_subsingleton _
  exact Limits.IsZero.of_iso hzero e.symm

attribute [local instance] IsCyclic.commGroup in
theorem fieldUnitsTateHMinusOne_card_eq_one
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    (g : L ≃ₐ[K] L) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Nat.card (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) = 1 := by
  letI : Subsingleton (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) :=
    ModuleCat.subsingleton_of_isZero
      (fieldUnitsTateHMinusOne_isZero K L g hg)
  exact Nat.card_unique

end
end LeanNTBench.LocalClassField
