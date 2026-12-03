/- @problem
id:          NT-0289
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/299
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option backward.isDefEq.respectTransparency false

namespace Neukirch_ANT_IV_7_Ex1




namespace Sec7

namespace IV_7_ex1

universe u
open CategoryTheory

variable {X : Type*} [AddCommGroup X]

/-- The subquotient `ker f / im g` (more precisely `ker f / (im g ∩ ker f)`;
under the standing hypothesis `f ∘ g = 0` one has `im g ⊆ ker f`, so this is the
group whose order is the index `(ker f : im g)` of the book). -/
abbrev qModule (f g : X →+ X) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

private def qMap {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y) (h : X →+ Y)
    (hf : h.comp fX = fY.comp h) (hg : h.comp gX = gY.comp h) :
    qModule fX gX →+ qModule fY gY := by
  let hk : fX.ker →+ fY.ker := {
    toFun x := ⟨h x, by
      change fY (h x) = 0
      have hh := congrArg (fun u : X →+ Y => u (x : X)) hf
      change h (fX x) = fY (h x) at hh
      rw [← hh, show fX (x : X) = 0 from x.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero h)
    map_add' x y := Subtype.ext (map_add h (x : X) (y : X)) }
  refine QuotientAddGroup.map _ _ hk ?_
  intro x hx
  change (x : X) ∈ gX.range at hx
  obtain ⟨y, hy⟩ := hx
  change h (x : X) ∈ gY.range
  refine ⟨h y, ?_⟩
  have hh := congrArg (fun u : X →+ Y => u y) hg
  change h (gX y) = gY (h y) at hh
  rw [← hy]
  exact hh.symm

private noncomputable def qShort {X : Type*} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) :
    CategoryTheory.ShortComplex AddCommGrpCat := by
  open CategoryTheory in
  exact ShortComplex.mk (AddCommGrpCat.ofHom g) (AddCommGrpCat.ofHom f) (by
    ext x
    change f (g x) = 0
    exact congrArg (fun u : X →+ X => u x) hfg)

private lemma qShort_range {X : Type*} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) :
    (qShort f g hfg).abToCycles.range =
      g.range.addSubgroupOf f.ker := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change g y = x.1
    exact congrArg Subtype.val hy
  · rintro ⟨y, hy⟩
    refine ⟨y, Subtype.ext ?_⟩
    change g y = x.1
    exact hy

private noncomputable def qShortMap {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y)
    (hX : fX.comp gX = 0) (hY : fY.comp gY = 0)
    (h : X →+ Y) (hf : h.comp fX = fY.comp h)
    (hg : h.comp gX = gY.comp h) :
    qShort fX gX hX ⟶ qShort fY gY hY where
  τ₁ := AddCommGrpCat.ofHom h
  τ₂ := AddCommGrpCat.ofHom h
  τ₃ := AddCommGrpCat.ofHom h
  comm₁₂ := by
    ext x
    have hh := congrArg (fun u : X →+ Y => u x) hg
    simpa [qShort] using hh.symm
  comm₂₃ := by
    ext x
    have hh := congrArg (fun u : X →+ Y => u x) hf
    simpa [qShort] using hh.symm

private noncomputable def qShortHomologyEquiv {X : Type*} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) :
    (qShort f g hfg).homology ≃ qModule f g := by
  let e := ((CategoryTheory.forget AddCommGrpCat).mapIso
    (qShort f g hfg).abHomologyIso).toEquiv
  rw [qShort_range] at e
  exact e

private noncomputable def periodicComplex {X : Type*} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0) :
    ChainComplex AddCommGrpCat ℕ := by
  open CategoryTheory in
  exact HomologicalComplex.alternatingConst (AddCommGrpCat.of X)
    (φ := AddCommGrpCat.ofHom f) (ψ := AddCommGrpCat.ofHom g)
    (by ext x; exact congrArg (fun u : X →+ X => u x) hgf)
    (by ext x; exact congrArg (fun u : X →+ X => u x) hfg)
    (fun _ _ hij => ComplexShape.down_nat_odd_add hij)

private noncomputable def periodicMap {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y)
    (hX : fX.comp gX = 0 ∧ gX.comp fX = 0)
    (hY : fY.comp gY = 0 ∧ gY.comp fY = 0)
    (h : X →+ Y) (hf : h.comp fX = fY.comp h)
    (hg : h.comp gX = gY.comp h) :
    periodicComplex (X := X) fX gX hX.1 hX.2 ⟶
      periodicComplex (X := Y) fY gY hY.1 hY.2 where
  f _ := AddCommGrpCat.ofHom h
  comm' := by
    rintro i j ⟨rfl⟩
    by_cases hj : Even (j + 1)
    · simp [periodicComplex, HomologicalComplex.alternatingConst, hj]
      simpa using congrArg AddCommGrpCat.ofHom hf.symm
    · simp [periodicComplex, HomologicalComplex.alternatingConst, hj]
      simpa using congrArg AddCommGrpCat.ofHom hg.symm

private noncomputable def periodicShort
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π)
    (hexact : Function.Exact i π) :
    CategoryTheory.ShortComplex (ChainComplex AddCommGrpCat ℕ) := by
  open CategoryTheory in
  refine ShortComplex.mk (periodicMap fA gA fB gB hA hB i hif hig)
    (periodicMap fB gB fC gC hB hC π hπf hπg) ?_
  apply HomologicalComplex.hom_ext
  intro n
  ext a
  change π (i a) = 0
  exact (hexact (i a)).2 ⟨a, rfl⟩

private theorem periodicShort_shortExact
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π) :
    (periodicShort i π fA gA fB gB fC gC hA hB hC hif hig hπf hπg hexact).ShortExact := by
  open CategoryTheory in
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (CategoryTheory.ShortComplex.ab_exact_iff_function_exact _).2
    exact hexact
  · exact (AddCommGrpCat.mono_iff_injective _).2 hi
  · exact (AddCommGrpCat.epi_iff_surjective _).2 hπ

private noncomputable def periodicEvenEquiv {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0) :
    (periodicComplex f g hfg hgf).homology 2 ≃ qModule f g := by
  let e := ((CategoryTheory.forget AddCommGrpCat).mapIso
    (HomologicalComplex.alternatingConstHomologyIsoEven
      (AddCommGrpCat.of X)
      (φ := AddCommGrpCat.ofHom f) (ψ := AddCommGrpCat.ofHom g)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hgf)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hfg)
      (fun _ _ hij => ComplexShape.down_nat_odd_add hij)
      (by simp) (by simp) (by norm_num : Even 2))).toEquiv
  exact e.trans (qShortHomologyEquiv f g hfg)

private noncomputable def periodicOddEquiv {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0) :
    (periodicComplex f g hfg hgf).homology 3 ≃ qModule g f := by
  let e := ((CategoryTheory.forget AddCommGrpCat).mapIso
    (HomologicalComplex.alternatingConstHomologyIsoOdd
      (AddCommGrpCat.of X)
      (φ := AddCommGrpCat.ofHom f) (ψ := AddCommGrpCat.ofHom g)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hgf)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hfg)
      (fun _ _ hij => ComplexShape.down_nat_odd_add hij)
      (by simp) (by simp) (by norm_num : Odd 3))).toEquiv
  exact e.trans (qShortHomologyEquiv g f hgf)

private noncomputable def periodicEvenFourEquiv {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0) :
    (periodicComplex f g hfg hgf).homology 4 ≃ qModule f g := by
  let e := ((CategoryTheory.forget AddCommGrpCat).mapIso
    (HomologicalComplex.alternatingConstHomologyIsoEven
      (AddCommGrpCat.of X)
      (φ := AddCommGrpCat.ofHom f) (ψ := AddCommGrpCat.ofHom g)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hgf)
      (by ext x; exact congrArg (fun u : X →+ X => u x) hfg)
      (fun _ _ hij => ComplexShape.down_nat_odd_add hij)
      (by simp) (by simp) (by norm_num : Even 4))).toEquiv
  exact e.trans (qShortHomologyEquiv f g hfg)

private theorem periodic_finite_two {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0)
    [Finite (qModule f g)] :
    Finite ((periodicComplex f g hfg hgf).homology 2) :=
  Finite.of_equiv _ (periodicEvenEquiv f g hfg hgf).symm

private theorem periodic_finite_three {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0)
    [Finite (qModule g f)] :
    Finite ((periodicComplex f g hfg hgf).homology 3) :=
  Finite.of_equiv _ (periodicOddEquiv f g hfg hgf).symm

private theorem periodic_finite_four {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0)
    [Finite (qModule f g)] :
    Finite ((periodicComplex f g hfg hgf).homology 4) :=
  Finite.of_equiv _ (periodicEvenFourEquiv f g hfg hgf).symm

private noncomputable def periodicEvenIso {X : Type u} [AddCommGroup X]
    (f g : X →+ X) (hfg : f.comp g = 0) (hgf : g.comp f = 0)
    {n : ℕ} (hp : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev n) n)
    (hn : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n))
    (he : Even n) :
    (periodicComplex f g hfg hgf).homology n ≅ (qShort f g hfg).homology := by
  exact HomologicalComplex.alternatingConstHomologyIsoEven
    (AddCommGrpCat.of X)
    (φ := AddCommGrpCat.ofHom f) (ψ := AddCommGrpCat.ofHom g)
    (by ext x; exact congrArg (fun u : X →+ X => u x) hgf)
    (by ext x; exact congrArg (fun u : X →+ X => u x) hfg)
    (fun _ _ hij => ComplexShape.down_nat_odd_add hij) hp hn he

private theorem periodicEvenIso_naturality {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y)
    (hX : fX.comp gX = 0 ∧ gX.comp fX = 0)
    (hY : fY.comp gY = 0 ∧ gY.comp fY = 0)
    (h : X →+ Y) (hf : h.comp fX = fY.comp h)
    (hg : h.comp gX = gY.comp h)
    {n : ℕ} (hp : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev n) n)
    (hn : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n))
    (he : Even n) :
    (periodicEvenIso fX gX hX.1 hX.2 hp hn he).inv ≫
      HomologicalComplex.homologyMap (periodicMap fX gX fY gY hX hY h hf hg) n ≫
      (periodicEvenIso fY gY hY.1 hY.2 hp hn he).hom =
      CategoryTheory.ShortComplex.homologyMap
        (qShortMap fX gX fY gY hX.1 hY.1 h hf hg) := by
  unfold periodicEvenIso HomologicalComplex.alternatingConstHomologyIsoEven
  simp only [CategoryTheory.ShortComplex.homologyMapIso_inv,
    CategoryTheory.ShortComplex.homologyMapIso_hom]
  unfold HomologicalComplex.homologyMap
  rw [← CategoryTheory.Category.assoc]
  rw [← CategoryTheory.ShortComplex.homologyMap_comp,
    ← CategoryTheory.ShortComplex.homologyMap_comp]
  congr 1

private theorem card_exact {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite Y] (f : X →+ Y) (g : Y →+ Z)
    (hexact : Function.Exact f g) :
    Nat.card Y = Nat.card f.range * Nat.card g.range := by
  have hker : f.range = g.ker := by
    ext y
    exact (hexact y).symm
  rw [← g.ker.card_mul_index, AddSubgroup.index_ker, ← hker]

private noncomputable def rangeEquivOfConjugate
    {X Y X' Y' : AddCommGrpCat.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (eX : X ≅ X') (eY : Y ≅ Y')
    (h : eX.inv ≫ f ≫ eY.hom = g) :
    f.hom.range ≃ g.hom.range := by
  have hnat : f ≫ eY.hom = eX.hom ≫ g := by
    rw [← cancel_epi eX.inv]
    simpa only [Category.assoc, eX.inv_hom_id_assoc] using h
  have hinv : eX.inv ≫ f = g ≫ eY.inv := by
    rw [← cancel_mono eY.hom]
    simpa only [Category.assoc, eY.inv_hom_id, Category.comp_id] using h
  refine ⟨(fun y => ⟨eY.hom y.1, ?_⟩),
    (fun y => ⟨eY.inv y.1, ?_⟩), ?_, ?_⟩
  · rcases y.2 with ⟨x, hx⟩
    refine ⟨eX.hom x, ?_⟩
    change g (eX.hom x) = eY.hom y.1
    rw [← hx]
    exact (congrArg (fun k : X ⟶ Y' => k x) hnat).symm
  · rcases y.2 with ⟨x, hx⟩
    refine ⟨eX.inv x, ?_⟩
    change f (eX.inv x) = eY.inv y.1
    rw [← hx]
    exact congrArg (fun k : X' ⟶ Y => k x) hinv
  · intro y
    exact Subtype.ext (eY.hom_inv_id_apply y.1)
  · intro y
    exact Subtype.ext (eY.inv_hom_id_apply y.1)

private theorem rangeCardOfConjugate
    {X Y X' Y' : AddCommGrpCat.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (eX : X ≅ X') (eY : Y ≅ Y')
    (h : eX.inv ≫ f ≫ eY.hom = g) :
    Nat.card f.hom.range = Nat.card g.hom.range :=
  Nat.card_congr (rangeEquivOfConjugate f g eX eY h)

/-- The quotient `q_{f,g}(X) = (ker f : im g) / (ker g : im f)`, as a rational
number (`Nat.card` of the two subquotients; junk value if either is infinite). -/
noncomputable def q (f g : X →+ X) : ℚ :=
  (Nat.card (qModule f g) : ℚ) / (Nat.card (qModule g f) : ℚ)

/-- `q_{f,g}(X)` is **defined**: both indices `(ker f : im g)` and
`(ker g : im f)` are finite. -/
def QDefined (f g : X →+ X) : Prop :=
  Finite (qModule f g) ∧ Finite (qModule g f)

private theorem periodic_finite_middle
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π)
    (hAf : QDefined fA gA) (hCf : QDefined fC gC) : QDefined fB gB := by
  let S := periodicShort i π fA gA fB gB fC gC hA hB hC hif hig hπf hπg hexact
  have hS : S.ShortExact := periodicShort_shortExact i π hi hπ hexact
    fA gA fB gB fC gC hA hB hC hif hig hπf hπg
  letI : Finite (qModule fA gA) := hAf.1
  letI : Finite (qModule gA fA) := hAf.2
  letI : Finite (qModule fC gC) := hCf.1
  letI : Finite (qModule gC fC) := hCf.2
  letI : Finite (S.X₁.homology 2) := periodic_finite_two fA gA hA.1 hA.2
  letI : Finite (S.X₃.homology 2) := periodic_finite_two fC gC hC.1 hC.2
  have hB2 : Finite (S.X₂.homology 2) := (hS.homology_exact₂ 2).ab_finite
  letI : Finite ((periodicComplex fB gB hB.1 hB.2).homology 2) := by
    change Finite (S.X₂.homology 2)
    exact hB2
  letI : Finite (S.X₁.homology 3) := periodic_finite_three fA gA hA.1 hA.2
  letI : Finite (S.X₃.homology 3) := periodic_finite_three fC gC hC.1 hC.2
  have hB3 : Finite (S.X₂.homology 3) := (hS.homology_exact₂ 3).ab_finite
  letI : Finite ((periodicComplex fB gB hB.1 hB.2).homology 3) := by
    change Finite (S.X₂.homology 3)
    exact hB3
  exact ⟨Finite.of_equiv _ (periodicEvenEquiv fB gB hB.1 hB.2),
    Finite.of_equiv _ (periodicOddEquiv fB gB hB.1 hB.2)⟩

private theorem periodic_finite_right
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π)
    (hAf : QDefined fA gA) (hBf : QDefined fB gB) : QDefined fC gC := by
  let S := periodicShort i π fA gA fB gB fC gC hA hB hC hif hig hπf hπg hexact
  have hS : S.ShortExact := periodicShort_shortExact i π hi hπ hexact
    fA gA fB gB fC gC hA hB hC hif hig hπf hπg
  letI : Finite (qModule fA gA) := hAf.1
  letI : Finite (qModule gA fA) := hAf.2
  letI : Finite (qModule fB gB) := hBf.1
  letI : Finite (qModule gB fB) := hBf.2
  letI : Finite (S.X₂.homology 3) := periodic_finite_three fB gB hB.1 hB.2
  letI : Finite (S.X₁.homology 2) := periodic_finite_two fA gA hA.1 hA.2
  have hC3 : Finite (S.X₃.homology 3) :=
    (hS.homology_exact₃ 3 2 (by simp)).ab_finite
  letI : Finite (S.X₂.homology 4) := periodic_finite_four fB gB hB.1 hB.2
  letI : Finite (S.X₁.homology 3) := periodic_finite_three fA gA hA.1 hA.2
  have hC4 : Finite (S.X₃.homology 4) :=
    (hS.homology_exact₃ 4 3 (by simp)).ab_finite
  letI : Finite ((periodicComplex fC gC hC.1 hC.2).homology 4) := by
    change Finite (S.X₃.homology 4)
    exact hC4
  letI : Finite ((periodicComplex fC gC hC.1 hC.2).homology 3) := by
    change Finite (S.X₃.homology 3)
    exact hC3
  exact ⟨Finite.of_equiv _ (periodicEvenFourEquiv fC gC hC.1 hC.2),
    Finite.of_equiv _ (periodicOddEquiv fC gC hC.1 hC.2)⟩

private theorem periodic_finite_left
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π)
    (hBf : QDefined fB gB) (hCf : QDefined fC gC) : QDefined fA gA := by
  let S := periodicShort i π fA gA fB gB fC gC hA hB hC hif hig hπf hπg hexact
  have hS : S.ShortExact := periodicShort_shortExact i π hi hπ hexact
    fA gA fB gB fC gC hA hB hC hif hig hπf hπg
  letI : Finite (qModule fB gB) := hBf.1
  letI : Finite (qModule gB fB) := hBf.2
  letI : Finite (qModule fC gC) := hCf.1
  letI : Finite (qModule gC fC) := hCf.2
  letI : Finite (S.X₃.homology 3) := periodic_finite_three fC gC hC.1 hC.2
  letI : Finite (S.X₂.homology 2) := periodic_finite_two fB gB hB.1 hB.2
  have hA2 : Finite (S.X₁.homology 2) :=
    (hS.homology_exact₁ 3 2 (by simp)).ab_finite
  letI : Finite (S.X₃.homology 4) := periodic_finite_four fC gC hC.1 hC.2
  letI : Finite (S.X₂.homology 3) := periodic_finite_three fB gB hB.1 hB.2
  have hA3 : Finite (S.X₁.homology 3) :=
    (hS.homology_exact₁ 4 3 (by simp)).ab_finite
  letI : Finite ((periodicComplex fA gA hA.1 hA.2).homology 2) := by
    change Finite (S.X₁.homology 2)
    exact hA2
  letI : Finite ((periodicComplex fA gA hA.1 hA.2).homology 3) := by
    change Finite (S.X₁.homology 3)
    exact hA3
  exact ⟨Finite.of_equiv _ (periodicEvenEquiv fA gA hA.1 hA.2),
    Finite.of_equiv _ (periodicOddEquiv fA gA hA.1 hA.2)⟩

private theorem periodic_card_identity
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π)
    (hAf : QDefined fA gA) (hBf : QDefined fB gB)
    (hCf : QDefined fC gC) :
    Nat.card (qModule fB gB) * Nat.card (qModule gA fA) *
        Nat.card (qModule gC fC) =
      Nat.card (qModule fA gA) * Nat.card (qModule fC gC) *
        Nat.card (qModule gB fB) := by
  let S := periodicShort i π fA gA fB gB fC gC hA hB hC hif hig hπf hπg hexact
  have hS : S.ShortExact := periodicShort_shortExact i π hi hπ hexact
    fA gA fB gB fC gC hA hB hC hif hig hπf hπg
  letI : Finite (qModule fA gA) := hAf.1
  letI : Finite (qModule gA fA) := hAf.2
  letI : Finite (qModule fB gB) := hBf.1
  letI : Finite (qModule gB fB) := hBf.2
  letI : Finite (qModule fC gC) := hCf.1
  letI : Finite (qModule gC fC) := hCf.2
  letI : Finite (S.X₁.homology 4) := periodic_finite_four fA gA hA.1 hA.2
  letI : Finite (S.X₂.homology 4) := periodic_finite_four fB gB hB.1 hB.2
  letI : Finite (S.X₃.homology 4) := periodic_finite_four fC gC hC.1 hC.2
  letI : Finite (S.X₁.homology 3) := periodic_finite_three fA gA hA.1 hA.2
  letI : Finite (S.X₂.homology 3) := periodic_finite_three fB gB hB.1 hB.2
  letI : Finite (S.X₃.homology 3) := periodic_finite_three fC gC hC.1 hC.2
  letI : Finite (S.X₁.homology 2) := periodic_finite_two fA gA hA.1 hA.2
  let f4 := HomologicalComplex.homologyMap S.f 4
  let g4 := HomologicalComplex.homologyMap S.g 4
  let δ43 := hS.δ 4 3 (by simp)
  let f3 := HomologicalComplex.homologyMap S.f 3
  let g3 := HomologicalComplex.homologyMap S.g 3
  let δ32 := hS.δ 3 2 (by simp)
  let f2 := HomologicalComplex.homologyMap S.f 2
  have heB4 : Function.Exact f4 g4 :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (hS.homology_exact₂ 4)
  have heC4 : Function.Exact g4 δ43 :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (hS.homology_exact₃ 4 3 (by simp))
  have heA3 : Function.Exact δ43 f3 :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (hS.homology_exact₁ 4 3 (by simp))
  have heB3 : Function.Exact f3 g3 :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (hS.homology_exact₂ 3)
  have heC3 : Function.Exact g3 δ32 :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (hS.homology_exact₃ 3 2 (by simp))
  have heA2 : Function.Exact δ32 f2 :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (hS.homology_exact₁ 3 2 (by simp))
  have hB4 := card_exact f4.hom g4.hom heB4
  have hC4 := card_exact g4.hom δ43.hom heC4
  have hA3 := card_exact δ43.hom f3.hom heA3
  have hB3 := card_exact f3.hom g3.hom heB3
  have hC3 := card_exact g3.hom δ32.hom heC3
  have hA2 := card_exact δ32.hom f2.hom heA2
  let eA4 := periodicEvenIso fA gA hA.1 hA.2 (by simp) (by simp) (by norm_num : Even 4)
  let eB4 := periodicEvenIso fB gB hB.1 hB.2 (by simp) (by simp) (by norm_num : Even 4)
  let eA2 := periodicEvenIso fA gA hA.1 hA.2 (by simp) (by simp) (by norm_num : Even 2)
  let eB2 := periodicEvenIso fB gB hB.1 hB.2 (by simp) (by simp) (by norm_num : Even 2)
  let qmap := ShortComplex.homologyMap
    (qShortMap fA gA fB gB hA.1 hB.1 i hif hig)
  have hr4 : Nat.card f4.hom.range = Nat.card qmap.hom.range := by
    apply rangeCardOfConjugate f4 qmap eA4 eB4
    exact periodicEvenIso_naturality fA gA fB gB hA hB i hif hig
      (by simp) (by simp) (by norm_num : Even 4)
  have hr2 : Nat.card f2.hom.range = Nat.card qmap.hom.range := by
    apply rangeCardOfConjugate f2 qmap eA2 eB2
    exact periodicEvenIso_naturality fA gA fB gB hA hB i hif hig
      (by simp) (by simp) (by norm_num : Even 2)
  have hrange : Nat.card f4.hom.range = Nat.card f2.hom.range := hr4.trans hr2.symm
  have hperiodic :
      Nat.card (S.X₂.homology 3) * Nat.card (S.X₁.homology 2) *
          Nat.card (S.X₃.homology 4) =
        Nat.card (S.X₁.homology 3) * Nat.card (S.X₃.homology 3) *
          Nat.card (S.X₂.homology 4) := by
    rw [hB3, hA2, hC4, hA3, hC3, hB4, ← hrange]
    ac_rfl
  have hcA2 := Nat.card_congr (periodicEvenEquiv fA gA hA.1 hA.2)
  have hcB4 := Nat.card_congr (periodicEvenFourEquiv fB gB hB.1 hB.2)
  have hcC4 := Nat.card_congr (periodicEvenFourEquiv fC gC hC.1 hC.2)
  have hcA3 := Nat.card_congr (periodicOddEquiv fA gA hA.1 hA.2)
  have hcB3 := Nat.card_congr (periodicOddEquiv fB gB hB.1 hB.2)
  have hcC3 := Nat.card_congr (periodicOddEquiv fC gC hC.1 hC.2)
  change Nat.card (S.X₁.homology 2) = _ at hcA2
  change Nat.card (S.X₂.homology 4) = _ at hcB4
  change Nat.card (S.X₃.homology 4) = _ at hcC4
  change Nat.card (S.X₁.homology 3) = _ at hcA3
  change Nat.card (S.X₂.homology 3) = _ at hcB3
  change Nat.card (S.X₃.homology 3) = _ at hcC3
  have hcard : Nat.card (qModule gB fB) * Nat.card (qModule fA gA) *
      Nat.card (qModule fC gC) =
      Nat.card (qModule gA fA) * Nat.card (qModule gC fC) *
        Nat.card (qModule fB gB) := by
    calc
      _ = Nat.card (S.X₂.homology 3) * Nat.card (S.X₁.homology 2) *
          Nat.card (S.X₃.homology 4) := by rw [hcB3, hcA2, hcC4]
      _ = Nat.card (S.X₁.homology 3) * Nat.card (S.X₃.homology 3) *
          Nat.card (S.X₂.homology 4) := hperiodic
      _ = _ := by rw [hcA3, hcC3, hcB4]
  calc
    _ = Nat.card (qModule gA fA) * Nat.card (qModule gC fC) *
        Nat.card (qModule fB gB) := by ac_rfl
    _ = Nat.card (qModule gB fB) * Nat.card (qModule fA gA) *
        Nat.card (qModule fC gC) := hcard.symm
    _ = _ := by ac_rfl

private theorem q_mul_of_card_identity
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : QDefined fA gA) (hB : QDefined fB gB) (hC : QDefined fC gC)
    (hc : Nat.card (qModule fB gB) * Nat.card (qModule gA fA) *
        Nat.card (qModule gC fC) =
      Nat.card (qModule fA gA) * Nat.card (qModule fC gC) *
        Nat.card (qModule gB fB)) :
    q fB gB = q fA gA * q fC gC := by
  letI : Finite (qModule gA fA) := hA.2
  letI : Finite (qModule gB fB) := hB.2
  letI : Finite (qModule gC fC) := hC.2
  have ha : (Nat.card (qModule gA fA) : ℚ) ≠ 0 := by
    exact_mod_cast (Finite.card_pos (α := qModule gA fA)).ne'
  have hb : (Nat.card (qModule gB fB) : ℚ) ≠ 0 := by
    exact_mod_cast (Finite.card_pos (α := qModule gB fB)).ne'
  have hc' : (Nat.card (qModule gC fC) : ℚ) ≠ 0 := by
    exact_mod_cast (Finite.card_pos (α := qModule gC fC)).ne'
  unfold q
  field_simp
  have hcast : (Nat.card (qModule fB gB) : ℚ) *
      (Nat.card (qModule gA fA) : ℚ) * (Nat.card (qModule gC fC) : ℚ) =
      (Nat.card (qModule fA gA) : ℚ) * (Nat.card (qModule fC gC) : ℚ) *
        (Nat.card (qModule gB fB) : ℚ) := by exact_mod_cast hc
  calc
    _ = (Nat.card (qModule fA gA) : ℚ) * (Nat.card (qModule fC gC) : ℚ) *
        (Nat.card (qModule gB fB) : ℚ) := hcast
    _ = _ := by ring

private theorem statement_same_universe
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π) :
    (QDefined fA gA → QDefined fC gC →
      QDefined fB gB ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fA gA → QDefined fB gB →
      QDefined fC gC ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fB gB → QDefined fC gC →
      QDefined fA gA ∧ q fB gB = q fA gA * q fC gC) := by
  have hmul (ha : QDefined fA gA) (hb : QDefined fB gB)
      (hc : QDefined fC gC) : q fB gB = q fA gA * q fC gC :=
    q_mul_of_card_identity fA gA fB gB fC gC ha hb hc
      (periodic_card_identity i π hi hπ hexact fA gA fB gB fC gC
        hA hB hC hif hig hπf hπg ha hb hc)
  constructor
  · intro ha hc
    have hb := periodic_finite_middle i π hi hπ hexact fA gA fB gB fC gC
      hA hB hC hif hig hπf hπg ha hc
    exact ⟨hb, hmul ha hb hc⟩
  constructor
  · intro ha hb
    have hc := periodic_finite_right i π hi hπ hexact fA gA fB gB fC gC
      hA hB hC hif hig hπf hπg ha hb
    exact ⟨hc, hmul ha hb hc⟩
  · intro hb hc
    have ha := periodic_finite_left i π hi hπ hexact fA gA fB gB fC gC
      hA hB hC hif hig hπf hπg hb hc
    exact ⟨ha, hmul ha hb hc⟩

private noncomputable def qEquivOfConjugate
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y)
    (e : X ≃+ Y)
    (hf : e.toAddMonoidHom.comp fX = fY.comp e.toAddMonoidHom)
    (hg : e.toAddMonoidHom.comp gX = gY.comp e.toAddMonoidHom) :
    qModule fX gX ≃ qModule fY gY := by
  have hf' : e.symm.toAddMonoidHom.comp fY = fX.comp e.symm.toAddMonoidHom := by
    ext y
    apply e.injective
    have hh := congrArg (fun k : X →+ Y => k (e.symm y)) hf
    change e (fX (e.symm y)) = fY (e (e.symm y)) at hh
    change e (e.symm (fY y)) = e (fX (e.symm y))
    simpa only [e.apply_symm_apply, e.symm_apply_apply] using hh.symm
  have hg' : e.symm.toAddMonoidHom.comp gY = gX.comp e.symm.toAddMonoidHom := by
    ext y
    apply e.injective
    have hh := congrArg (fun k : X →+ Y => k (e.symm y)) hg
    change e (gX (e.symm y)) = gY (e (e.symm y)) at hh
    change e (e.symm (gY y)) = e (gX (e.symm y))
    simpa only [e.apply_symm_apply, e.symm_apply_apply] using hh.symm
  let forward := qMap fX gX fY gY e.toAddMonoidHom hf hg
  let backward := qMap fY gY fX gX e.symm.toAddMonoidHom hf' hg'
  refine ⟨forward, backward, ?_, ?_⟩
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      change (QuotientAddGroup.mk (⟨e.symm (e x.1), _⟩ : fX.ker)) =
        QuotientAddGroup.mk x
      simp
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      change (QuotientAddGroup.mk (⟨e (e.symm x.1), _⟩ : fY.ker)) =
        QuotientAddGroup.mk x
      simp

private def liftHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) : ULift.{u} X →+ ULift.{u} Y :=
  (AddEquiv.ulift.symm.toAddMonoidHom).comp
    (f.comp AddEquiv.ulift.toAddMonoidHom)

private theorem liftHom_comp {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) :
    (liftHom g).comp (liftHom f) = liftHom (g.comp f) := by
  ext x
  rfl

private theorem liftHom_zero {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] :
    liftHom (0 : X →+ Y) = 0 := by
  ext x
  rfl

private noncomputable def liftQEquiv {X : Type*} [AddCommGroup X]
    (f g : X →+ X) :
    qModule f g ≃ qModule (liftHom f) (liftHom g) :=
  qEquivOfConjugate f g (liftHom f) (liftHom g) AddEquiv.ulift.symm
    (by ext x; rfl) (by ext x; rfl)

private theorem liftQDefined_iff {X : Type*} [AddCommGroup X]
    (f g : X →+ X) :
    QDefined (liftHom f) (liftHom g) ↔ QDefined f g := by
  constructor
  · intro h
    letI := h.1
    letI := h.2
    exact ⟨Finite.of_equiv _ (liftQEquiv f g).symm,
      Finite.of_equiv _ (liftQEquiv g f).symm⟩
  · intro h
    letI := h.1
    letI := h.2
    exact ⟨Finite.of_equiv _ (liftQEquiv f g),
      Finite.of_equiv _ (liftQEquiv g f)⟩

private theorem liftQ_eq {X : Type*} [AddCommGroup X]
    (f g : X →+ X) : q (liftHom f) (liftHom g) = q f g := by
  unfold q
  rw [Nat.card_congr (liftQEquiv f g).symm,
    Nat.card_congr (liftQEquiv g f).symm]

universe u₁ u₂ u₃

private theorem statement_any_universe
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π) :
    (QDefined fA gA → QDefined fC gC →
      QDefined fB gB ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fA gA → QDefined fB gB →
      QDefined fC gC ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fB gB → QDefined fC gC →
      QDefined fA gA ∧ q fB gB = q fA gA * q fC gC) := by
  let i' : ULift.{max u₁ (max u₂ u₃)} A →+
      ULift.{max u₁ (max u₂ u₃)} B := liftHom i
  let π' : ULift.{max u₁ (max u₂ u₃)} B →+
      ULift.{max u₁ (max u₂ u₃)} C := liftHom π
  have hi' : Function.Injective i' := by
    intro x y hxy
    apply ULift.ext
    exact hi (congrArg ULift.down hxy)
  have hπ' : Function.Surjective π' := by
    intro c
    obtain ⟨b, hb⟩ := hπ c.down
    exact ⟨ULift.up b, ULift.ext _ _ hb⟩
  have he' : Function.Exact i' π' := by
    intro b
    constructor
    · intro hb
      have hb' : π b.down = 0 := congrArg ULift.down hb
      obtain ⟨a, ha⟩ := (hexact b.down).mp hb'
      exact ⟨ULift.up a, ULift.ext _ _ ha⟩
    · rintro ⟨a, ha⟩
      have ha' : i a.down = b.down := congrArg ULift.down ha
      apply ULift.ext
      exact (hexact b.down).mpr ⟨a.down, ha'⟩
  have hA' : (liftHom fA).comp (liftHom gA) = 0 ∧
      (liftHom gA).comp (liftHom fA) = 0 := by
    constructor <;> rw [liftHom_comp, ← liftHom_zero]
    · exact congrArg liftHom hA.1
    · exact congrArg liftHom hA.2
  have hB' : (liftHom fB).comp (liftHom gB) = 0 ∧
      (liftHom gB).comp (liftHom fB) = 0 := by
    constructor <;> rw [liftHom_comp, ← liftHom_zero]
    · exact congrArg liftHom hB.1
    · exact congrArg liftHom hB.2
  have hC' : (liftHom fC).comp (liftHom gC) = 0 ∧
      (liftHom gC).comp (liftHom fC) = 0 := by
    constructor <;> rw [liftHom_comp, ← liftHom_zero]
    · exact congrArg liftHom hC.1
    · exact congrArg liftHom hC.2
  have hif' : i'.comp (liftHom fA) = (liftHom fB).comp i' := by
    simpa only [i', liftHom_comp] using congrArg liftHom hif
  have hig' : i'.comp (liftHom gA) = (liftHom gB).comp i' := by
    simpa only [i', liftHom_comp] using congrArg liftHom hig
  have hπf' : π'.comp (liftHom fB) = (liftHom fC).comp π' := by
    simpa only [π', liftHom_comp] using congrArg liftHom hπf
  have hπg' : π'.comp (liftHom gB) = (liftHom gC).comp π' := by
    simpa only [π', liftHom_comp] using congrArg liftHom hπg
  have lifted := statement_same_universe i' π' hi' hπ' he'
    (liftHom fA) (liftHom gA) (liftHom fB) (liftHom gB)
    (liftHom fC) (liftHom gC) hA' hB' hC' hif' hig' hπf' hπg'
  constructor
  · intro ha hc
    obtain ⟨hb, hq⟩ := lifted.1
      ((liftQDefined_iff fA gA).2 ha) ((liftQDefined_iff fC gC).2 hc)
    exact ⟨(liftQDefined_iff fB gB).1 hb, by
      simpa only [liftQ_eq] using hq⟩
  constructor
  · intro ha hb
    obtain ⟨hc, hq⟩ := lifted.2.1
      ((liftQDefined_iff fA gA).2 ha) ((liftQDefined_iff fB gB).2 hb)
    exact ⟨(liftQDefined_iff fC gC).1 hc, by
      simpa only [liftQ_eq] using hq⟩
  · intro hb hc
    obtain ⟨ha, hq⟩ := lifted.2.2
      ((liftQDefined_iff fB gB).2 hb) ((liftQDefined_iff fC gC).2 hc)
    exact ⟨(liftQDefined_iff fA gA).1 ha, by
      simpa only [liftQ_eq] using hq⟩

/-- **IV.§7, Exercise 1** (p. 314). "Let `f, g` be endomorphisms of an abelian
group `A` such that `f ∘ g = g ∘ f = 0`. Make sense of the following statement.
The quotient `q_{f,g}(A) = (ker f : im g)/(ker g : im f)` is multiplicative."

We make sense of the statement exactly as the book does for the Herbrand quotient
in (7.3): for every short exact sequence `0 → A → B → C → 0` of abelian groups
equipped with endomorphisms `f, g` (with `f∘g = g∘f = 0`) compatible with the
maps of the sequence, one has

  `q_{f,g}(B) = q_{f,g}(A) · q_{f,g}(C)`

*in the sense that, whenever two of the three quotients are defined, so is the
third, and the identity holds*. -/
theorem statement
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    -- the short exact sequence 0 → A → B → C → 0
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : Function.Exact i π)
    -- the endomorphisms f, g on each term, with f∘g = g∘f = 0
    (fA gA : A →+ A) (fB gB : B →+ B) (fC gC : C →+ C)
    (hA : fA.comp gA = 0 ∧ gA.comp fA = 0)
    (hB : fB.comp gB = 0 ∧ gB.comp fB = 0)
    (hC : fC.comp gC = 0 ∧ gC.comp fC = 0)
    -- compatibility of f and g with the maps of the sequence
    (hif : i.comp fA = fB.comp i) (hig : i.comp gA = gB.comp i)
    (hπf : π.comp fB = fC.comp π) (hπg : π.comp gB = gC.comp π) :
    -- whenever two of the three quotients are defined, so is the third,
    -- and q_{f,g}(B) = q_{f,g}(A) · q_{f,g}(C)
    (QDefined fA gA → QDefined fC gC →
      QDefined fB gB ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fA gA → QDefined fB gB →
      QDefined fC gC ∧ q fB gB = q fA gA * q fC gC) ∧
    (QDefined fB gB → QDefined fC gC →
      QDefined fA gA ∧ q fB gB = q fA gA * q fC gC) := by
  exact statement_any_universe i π hi hπ hexact fA gA fB gB fC gC
    hA hB hC hif hig hπf hπg

end IV_7_ex1

end Sec7

end Neukirch_ANT_IV_7_Ex1
