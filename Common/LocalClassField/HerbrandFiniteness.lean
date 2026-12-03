/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/Herbrand/HerbrandFiniteness.lean.
-/
import Common.LocalClassField.HerbrandFinite

set_option autoImplicit false

open CategoryTheory

namespace CyclicCohomology.ProfiniteCohomology.Herbrand

noncomputable section

private theorem finite_middle_of_exact
    {X Y Z : Type} [Group X] [Group Y] [Group Z]
    (f : X →* Y) (g : Y →* Z)
    (hexact : MonoidHom.range f = MonoidHom.ker g)
    [Finite X] [Finite Z] : Finite Y := by
  apply g.finite_iff_finite_ker_range.mpr
  constructor
  · let : Finite (MonoidHom.range f) :=
      Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [← hexact]
    infer_instance
  · infer_instance

private theorem finite_middle_of_moduleCat_exact
    {X Y Z : ModuleCat.{0} ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hexact : Function.Exact f g)
    [Finite X] [Finite Z] : Finite Y := by
  let fm : Multiplicative X →* Multiplicative Y :=
    f.hom.toAddMonoidHom.toMultiplicative
  let gm : Multiplicative Y →* Multiplicative Z :=
    g.hom.toAddMonoidHom.toMultiplicative
  exact finite_middle_of_exact
    (X := Multiplicative X) (Y := Multiplicative Y)
    (Z := Multiplicative Z) fm gm
    (mulExact_of_moduleCat_exact f g hexact).monoidHom_ker_eq.symm

/-- In a short exact sequence of cyclic modules, finiteness of the
arithmetic Herbrand groups at both ends implies finiteness in the middle. -/
theorem herbrandQuotientDefined_middle_of_left_right
    {G A B C : Type} [Group G] [Fintype G]
    [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C]
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hA : HerbrandQuotientDefined G A σ)
    (hC : HerbrandQuotientDefined G C σ) :
    HerbrandQuotientDefined G B σ := by
  let : Finite (HerbrandH0 G A) := hA.1
  let : Finite (HerbrandHMinusOne G A σ) := hA.2
  let : Finite (HerbrandH0 G C) := hC.1
  let : Finite (HerbrandHMinusOne G C σ) := hC.2
  letI : IsCyclic G := ⟨⟨σ, hgen⟩⟩
  letI : CommGroup G := IsCyclic.commGroup
  let S := periodicShortComplex σ i j hi hj hker
  have hS : S.ShortExact :=
    periodicShortComplex_shortExact σ i j hi hj hker hinj hsurj
  let eA2 := periodicEvenHerbrandHMinusOneIso
    (G := G) (A := A) (n := 2) σ hgen (by simp : Even 2)
  let eC2 := periodicEvenHerbrandHMinusOneIso
    (G := G) (A := C) (n := 2) σ hgen (by simp : Even 2)
  let : Finite (S.X₁.homology 2) := finite_source_of_moduleIso eA2
  let : Finite (S.X₃.homology 2) := finite_source_of_moduleIso eC2
  let hB2 : Finite (S.X₂.homology 2) :=
    finite_middle_of_moduleCat_exact
      (HomologicalComplex.homologyMap S.f 2)
      (HomologicalComplex.homologyMap S.g 2)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₂ 2))
  let eB2 := periodicEvenHerbrandHMinusOneIso
    (G := G) (A := B) (n := 2) σ hgen (by simp : Even 2)
  letI : Finite ((Rep.FiniteCyclicGroup.moduleCatChainComplex
      (Rep.ofMulDistribMulAction G B) σ).homology 2) := by
    change Finite (S.X₂.homology 2)
    exact hB2
  let hminus : Finite (HerbrandHMinusOne G B σ) :=
    finite_target_of_moduleIso eB2
  let eA3 := periodicOddHerbrandHZeroIso
    (G := G) (A := A) (n := 3) σ hgen (⟨1, rfl⟩ : Odd 3)
  let eC3 := periodicOddHerbrandHZeroIso
    (G := G) (A := C) (n := 3) σ hgen (⟨1, rfl⟩ : Odd 3)
  let : Finite (S.X₁.homology 3) := finite_source_of_moduleIso eA3
  let : Finite (S.X₃.homology 3) := finite_source_of_moduleIso eC3
  let hB3 : Finite (S.X₂.homology 3) :=
    finite_middle_of_moduleCat_exact
      (HomologicalComplex.homologyMap S.f 3)
      (HomologicalComplex.homologyMap S.g 3)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₂ 3))
  let eB3 := periodicOddHerbrandHZeroIso
    (G := G) (A := B) (n := 3) σ hgen (⟨1, rfl⟩ : Odd 3)
  letI : Finite ((Rep.FiniteCyclicGroup.moduleCatChainComplex
      (Rep.ofMulDistribMulAction G B) σ).homology 3) := by
    change Finite (S.X₂.homology 3)
    exact hB3
  let hzero : Finite (HerbrandH0 G B) :=
    finite_target_of_moduleIso eB3
  exact ⟨hzero, hminus⟩

/-- The exact-sequence Herbrand quotient identity after finiteness is known. -/
theorem herbrandQuotient_multiplicative_of_shortExact
    {G A B C : Type} [Group G] [Fintype G]
    [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    [MulDistribMulAction G C]
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite (HerbrandH0 G A)] [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandH0 G B)] [Finite (HerbrandHMinusOne G B σ)]
    [Finite (HerbrandH0 G C)] [Finite (HerbrandHMinusOne G C σ)] :
    herbrandQuotient (G := G) (A := B) σ =
      herbrandQuotient (G := G) (A := A) σ *
        herbrandQuotient (G := G) (A := C) σ :=
  herbrandQuotient_exact_multiplicative
    i j hi hj hker hinj hsurj σ hgen

/-- A finite cyclic coefficient module has Herbrand quotient one. -/
theorem herbrandQuotient_eq_one_of_finite_module
    {G A : Type} [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite A] :
    herbrandQuotient (G := G) (A := A) σ = 1 :=
  herbrandQuotient_finite_module_eq_one σ hgen

end
end CyclicCohomology.ProfiniteCohomology.Herbrand
