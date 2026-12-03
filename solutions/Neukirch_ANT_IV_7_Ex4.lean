import Mathlib

set_option backward.isDefEq.respectTransparency false

/- Reused proof machinery from the complete solutions to IV.§7, Exercises 1 and 2.
   All helpers remain private to their original namespaces. -/


namespace NT0291_ProofSupport_Ex1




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

end NT0291_ProofSupport_Ex1

namespace NT0291_ProofSupport_Ex2




namespace Sec7

namespace IV_7_ex2

variable {X : Type*} [AddCommGroup X]

/-- The subquotient `ker f / (im g ∩ ker f)` of exercise 1 (duplicated locally). -/
abbrev qModule (f g : X →+ X) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- `q_{f,g}(X) = (ker f : im g)/(ker g : im f)` of exercise 1 (duplicated locally). -/
noncomputable def q (f g : X →+ X) : ℚ :=
  (Nat.card (qModule f g) : ℚ) / (Nat.card (qModule g f) : ℚ)

/-- `q_{f,g}(X)` is defined: both subquotients are finite (as in exercise 1). -/
def QDefined (f g : X →+ X) : Prop :=
  Finite (qModule f g) ∧ Finite (qModule g f)

/-- `q_{0,f}` is the quotient `q_{f,g}` of exercise 1 with first endomorphism `0`
and second endomorphism `f`: `q_{0,f}(X) = (ker 0 : im f)/(ker f : im 0)`, i.e.
`(X : fX) / #(ker f)`. (Note `0 ∘ f = f ∘ 0 = 0` holds automatically.) -/
noncomputable def q0 (f : X →+ X) : ℚ := q (0 : X →+ X) f

/-- `q_{0,f}(X)` is defined (both indices finite). -/
def Q0Defined (f : X →+ X) : Prop := QDefined (0 : X →+ X) f

private theorem card_cokernel (f : X →+ X) :
    Nat.card (qModule 0 f) = f.range.index := by
  change f.range.relIndex (0 : X →+ X).ker = _
  simp

private theorem card_kernel (f : X →+ X) :
    Nat.card (qModule f 0) = Nat.card f.ker := by
  change (0 : X →+ X).range.relIndex f.ker = _
  simp

private theorem q0_eq (f : X →+ X) :
    q0 f = (f.range.index : ℚ) / Nat.card f.ker := by
  simp only [q0, q, card_cokernel, card_kernel]

private theorem kernel_card_ne_zero (f : X →+ X) (hf : Q0Defined f) :
    Nat.card f.ker ≠ 0 := by
  haveI := hf.2
  rw [← card_kernel f]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

private theorem index_card_comp (f g : X →+ X) :
    (g.comp f).range.index * Nat.card g.ker * Nat.card f.ker =
      g.range.index * f.range.index * Nat.card (g.comp f).ker := by
  have hle : f.ker ≤ (g.comp f).ker := by
    intro x hx
    change g (f x) = 0
    rw [show f x = 0 from hx, map_zero]
  have hmap : ((g.comp f).ker).map f = f.range ⊓ g.ker := by
    change (g.ker.comap f).map f = _
    exact AddSubgroup.map_comap_eq _ _
  have hk := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup X)
    f.ker (g.comp f).ker bot_le hle
  simp only [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker, hmap] at hk
  have hg := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup X)
    (f.range ⊓ g.ker) g.ker bot_le inf_le_right
  simp only [AddSubgroup.relIndex_bot_left, AddSubgroup.inf_relIndex_right] at hg
  have hf := AddSubgroup.relIndex_mul_index
    (show f.range ≤ f.range ⊔ g.ker from le_sup_left)
  simp only [AddSubgroup.relIndex_sup_left] at hf
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map]
  rw [← hg, ← hf, ← hk]
  ring

/-- **IV.§7, Exercise 2** (p. 314). "Let `f, g` be two commuting endomorphisms
of an abelian group `A`. Show that `q_{0,gf}(A) = q_{0,g}(A) q_{0,f}(A)`,
provided all quotients are defined."

Here `gf` is the composite `g ∘ f` (which equals `f ∘ g` by commutativity). -/
theorem statement {A : Type*} [AddCommGroup A]
    (f g : A →+ A) (hcomm : f.comp g = g.comp f)
    (hgf : Q0Defined (g.comp f)) (hg : Q0Defined g) (hf : Q0Defined f) :
    q0 (g.comp f) = q0 g * q0 f := by
  have _ := hcomm
  rw [q0_eq, q0_eq, q0_eq]
  have hgf0 : (Nat.card (g.comp f).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hgf)
  have hg0 : (Nat.card g.ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hg)
  have hf0 : (Nat.card f.ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hf)
  apply (div_eq_iff hgf0).2
  field_simp
  exact_mod_cast index_card_comp f g

end IV_7_ex2

end Sec7

end NT0291_ProofSupport_Ex2

namespace Neukirch_ANT_IV_7_Ex3




namespace Sec7

namespace IV_7_ex3

section HerbrandMachinery

variable (p : ℕ) {A : Type*} [AddCommGroup A] (σ : AddMonoid.End A)

/-- The norm `N_G = 1 + σ + ⋯ + σ^{p−1}` of the cyclic group `G = ⟨σ⟩` of order
`p`, as an element of the endomorphism ring `AddMonoid.End A`. -/
noncomputable def norm : AddMonoid.End A := ∑ i ∈ Finset.range p, σ ^ i

/-- The fixed module `A^G = {a ∈ A | a^σ = a} = ker(σ − 1)`. -/
noncomputable abbrev fixedSubgroup : AddSubgroup A := AddMonoidHom.ker (σ - 1)

/-- `{}_{N_G}A = {a ∈ A | N_G a = 0}`, the kernel of the norm. -/
noncomputable abbrev normKernel : AddSubgroup A := AddMonoidHom.ker (norm p σ)

/-- `H⁰(G,A) = A^G / N_G A`, as a genuine quotient group. (Under `σ ^ p = 1`
one has `N_G A ⊆ A^G`, so `(N_G A).addSubgroupOf A^G` is honestly `N_G A`.) -/
noncomputable abbrev H0 : Type _ :=
  ↥(fixedSubgroup σ) ⧸ ((AddMonoidHom.range (norm p σ)).addSubgroupOf (fixedSubgroup σ))

/-- `H⁻¹(G,A) = {}_{N_G}A / I_G A`, as a genuine quotient group, where
`I_G A = (σ − 1)A`. (Under `σ ^ p = 1` one has `(σ−1)A ⊆ ker N_G`.) -/
noncomputable abbrev Hneg1 : Type _ :=
  ↥(normKernel p σ) ⧸ ((AddMonoidHom.range (σ - 1)).addSubgroupOf (normKernel p σ))

/-- (7.2): the Herbrand quotient `h(G,A)` is **defined**, i.e. both orders
`#H⁰(G,A)` and `#H⁻¹(G,A)` are finite. -/
def HerbrandDefined : Prop := Finite (H0 p σ) ∧ Finite (Hneg1 p σ)

/-- (7.2): the Herbrand quotient `h(G,A) = #H⁰(G,A) / #H⁻¹(G,A)`, as a rational
number (junk value if not defined). -/
noncomputable def herbrand : ℚ :=
  (Nat.card (H0 p σ) : ℚ) / (Nat.card (Hneg1 p σ) : ℚ)

end HerbrandMachinery

section Q0p

variable (p : ℕ)

/-- The subquotient `ker f / (im g ∩ ker f)` of exercise 1 (duplicated locally). -/
abbrev qModule {B : Type*} [AddCommGroup B] (f g : B →+ B) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- Multiplication by `p` as an endomorphism of the abelian group `B` (the
endomorphism `p` in the notation `q_{0,p}`). -/
def pmul (B : Type*) [AddCommGroup B] : B →+ B where
  toFun b := p • b
  map_zero' := smul_zero p
  map_add' a b := smul_add p a b

/-- `q_{0,p}(B) = (ker 0 : im p)/(ker p : im 0) = (B : pB) / #B[p]`, the
quotient `q_{f,g}` of exercise 1 with first endomorphism `0` and second
endomorphism multiplication by `p`. -/
noncomputable def q0p (B : Type*) [AddCommGroup B] : ℚ :=
  (Nat.card (qModule (0 : B →+ B) (pmul p B)) : ℚ) /
    (Nat.card (qModule (pmul p B) (0 : B →+ B)) : ℚ)

/-- `q_{0,p}(B)` is defined: both `(B : pB)` and `#B[p]` are finite. -/
def Q0pDefined (B : Type*) [AddCommGroup B] : Prop :=
  Finite (qModule (0 : B →+ B) (pmul p B)) ∧
    Finite (qModule (pmul p B) (0 : B →+ B))

end Q0p

private theorem norm_mul_difference {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    (norm p σ) * (σ - 1) = 0 := by
  unfold norm
  rw [geom_sum_mul, hσ, sub_self]

private theorem difference_mul_norm {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    (σ - 1) * norm p σ = 0 := by
  unfold norm
  rw [mul_geom_sum, hσ, sub_self]

private theorem norm_apply_fixed {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (x : fixedSubgroup σ) :
    norm p σ (x : A) = p • (x : A) := by
  have hx : σ (x : A) = x := by
    have h := x.property
    change σ (x : A) - x = 0 at h
    exact sub_eq_zero.mp h
  have hpow (n : ℕ) : (σ ^ n) (x : A) = x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change σ ((σ ^ n) (x : A)) = x
      rw [ih, hx]
  have hsum (s : Finset ℕ) :
      (∑ i ∈ s, σ ^ i) (x : A) = ∑ i ∈ s, (σ ^ i) (x : A) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      change (σ ^ a) (x : A) + (∑ i ∈ s, σ ^ i) (x : A) =
        (σ ^ a) (x : A) + ∑ i ∈ s, (σ ^ i) (x : A)
      rw [ih]
  rw [norm, hsum]
  simp only [hpow, Finset.sum_const, Finset.card_range]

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

private theorem qMap_surjective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (fX gX : X →+ X) (fY gY : Y →+ Y) (h : X →+ Y)
    (hf : h.comp fX = fY.comp h) (hg : h.comp gX = gY.comp h)
    (hker : ∀ y : fY.ker,
      ∃ x : fX.ker, h x = y) :
    Function.Surjective (qMap fX gX fY gY h hf hg) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨x, hx⟩ := hker y
    refine ⟨QuotientAddGroup.mk x, ?_⟩
    change QuotientAddGroup.mk (⟨h x, _⟩ : fY.ker) = QuotientAddGroup.mk y
    exact congrArg QuotientAddGroup.mk (Subtype.ext hx)

private theorem Q0pDefined_range {A : Type*} [AddCommGroup A]
    (p : ℕ) (D : A →+ A) (hq : Q0pDefined p A) :
    Q0pDefined p D.range := by
  let r : A →+ D.range := D.rangeRestrict
  have hr : Function.Surjective r := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hpcomm : r.comp (pmul p A) = (pmul p D.range).comp r := by
    ext x
    exact D.map_nsmul x p
  have hzero : r.comp (0 : A →+ A) =
      (0 : D.range →+ D.range).comp r := by ext x; simp
  have hfirst : Finite (qModule (0 : D.range →+ D.range) (pmul p D.range)) := by
    letI := hq.1
    apply Finite.of_surjective
      (qMap (0 : A →+ A) (pmul p A)
        (0 : D.range →+ D.range) (pmul p D.range) r hzero hpcomm)
    apply qMap_surjective
    intro y
    obtain ⟨x, hx⟩ := hr y.1
    exact ⟨⟨x, by simp⟩, by simpa only [r] using hx⟩
  have hkerA : Finite (pmul p A).ker := by
    letI := hq.2
    have e : qModule (pmul p A) (0 : A →+ A) ≃ (pmul p A).ker := by
      convert
        (QuotientAddGroup.quotientBot (G := (pmul p A).ker)).toEquiv
      simp
    exact Finite.of_equiv _ e
  have hkerR : Finite (pmul p D.range).ker := by
    letI := hkerA
    apply Finite.of_injective
      (fun x : (pmul p D.range).ker =>
        (⟨(x.1 : A), by
          exact congrArg Subtype.val x.property⟩ : (pmul p A).ker))
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (pmul p A).ker => (z : A)) hxy))
  have hsecond : Finite (qModule (pmul p D.range) (0 : D.range →+ D.range)) := by
    letI := hkerR
    have e : qModule (pmul p D.range) (0 : D.range →+ D.range) ≃
        (pmul p D.range).ker := by
      convert
        (QuotientAddGroup.quotientBot (G := (pmul p D.range).ker)).toEquiv
      simp
    exact Finite.of_equiv _ e.symm
  exact ⟨hfirst, hsecond⟩

private def geomCorrection {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) : AddMonoid.End A :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range i, σ ^ j

private theorem difference_mul_geomCorrection {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) :
    (σ - 1) * geomCorrection p σ = norm p σ - p • (1 : AddMonoid.End A) := by
  calc
    _ = ∑ i ∈ Finset.range p, (σ - 1) * (∑ j ∈ Finset.range i, σ ^ j) := by
      simp only [geomCorrection, Finset.mul_sum]
    _ = ∑ i ∈ Finset.range p, (σ ^ i - 1) := by
      congr 1
      ext i
      exact mul_geom_sum σ i
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [norm, Finset.sum_const, Finset.card_range]

private theorem geomCorrection_commute_difference {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) :
    Commute (geomCorrection p σ) (σ - 1) := by
  apply Commute.sum_left
  intro i hi
  apply Commute.sum_left
  intro j hj
  exact (Commute.pow_self σ j).sub_right (Commute.one_right _)

private theorem p_mul_range_le_difference_range {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    (pmul p ((σ - 1 : AddMonoid.End A).range)).range ≤
      ((σ - 1 : AddMonoid.End A).rangeRestrict.comp
        ((σ - 1 : AddMonoid.End A).range.subtype)).range := by
  let D : AddMonoid.End A := σ - 1
  let T : AddMonoid.End A := geomCorrection p σ
  have hcomm : Commute T D := geomCorrection_commute_difference p σ
  have hformula : D * T = norm p σ - p • (1 : AddMonoid.End A) :=
    difference_mul_geomCorrection p σ
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨a, ha⟩ := x.2
  have hN : norm p σ (x : A) = 0 := by
    rw [← ha]
    have h := norm_mul_difference p σ hσ
    exact congrArg (fun k : AddMonoid.End A => k a) h
  have hT : T (x : A) ∈ D.range := by
    refine ⟨T a, ?_⟩
    rw [← ha]
    exact congrArg (fun k : AddMonoid.End A => k a) hcomm.eq.symm
  let z : D.range := ⟨-(T (x : A)), D.range.neg_mem hT⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  have hf := congrArg (fun k : AddMonoid.End A => k (x : A)) hformula
  change D (T (x : A)) = norm p σ (x : A) - p • (x : A) at hf
  change D (-(T (x : A))) = p • (x : A)
  rw [map_neg, hf, hN]
  simp

private theorem finite_range_mod_difference {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    Finite (↥(σ - 1 : AddMonoid.End A).range ⧸
      ((σ - 1 : AddMonoid.End A).rangeRestrict.comp
        ((σ - 1 : AddMonoid.End A).range.subtype)).range) := by
  let I : AddSubgroup A := (σ - 1).range
  let f : I →+ I := (σ - 1).rangeRestrict.comp I.subtype
  have hpI := Q0pDefined_range p (σ - 1) hqA
  letI : Finite (qModule (0 : I →+ I) (pmul p I)) := hpI.1
  have hle : (pmul p I).range ≤ f.range := by
    exact p_mul_range_le_difference_range p σ hσ
  let quotientMap : I ⧸ (pmul p I).range →+ I ⧸ f.range :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id I) hle
  have hs : Function.Surjective quotientMap := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H x => exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hfinite : Finite (I ⧸ (pmul p I).range) := by
    let e : (0 : I →+ I).ker ≃+ I :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by simp⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => rfl
        map_add' := fun x y => rfl }
    have he : ((pmul p I).range.addSubgroupOf (0 : I →+ I).ker).map e.toAddMonoidHom =
        (pmul p I).range := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨x, rfl⟩
        exact ⟨⟨pmul p I x, by simp⟩, ⟨x, rfl⟩, rfl⟩
    let eqv := QuotientAddGroup.congr
      ((pmul p I).range.addSubgroupOf (0 : I →+ I).ker)
      (pmul p I).range e he
    exact Finite.of_equiv (qModule (0 : I →+ I) (pmul p I)) eqv.toEquiv
  exact Finite.of_surjective quotientMap hs

private def sigmaOnRange {A : Type*} [AddCommGroup A]
    (σ : AddMonoid.End A) : AddMonoid.End (σ - 1).range :=
  { toFun := fun x => ⟨σ x.1, by
      obtain ⟨a, ha⟩ := x.2
      refine ⟨σ a, ?_⟩
      rw [← ha]
      change (σ - 1) (σ a) = σ ((σ - 1) a)
      have h : (σ - 1) * σ = σ * (σ - 1) := by
        noncomm_ring
      exact congrArg (fun f : AddMonoid.End A => f a) h⟩
    map_zero' := Subtype.ext (map_zero σ)
    map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1) }

private theorem sigmaOnRange_pow {A : Type*} [AddCommGroup A]
    (σ : AddMonoid.End A) (n : ℕ) (x : (σ - 1).range) :
    (((sigmaOnRange σ) ^ n) x).1 = (σ ^ n) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change σ ((((sigmaOnRange σ) ^ n) x).1) = (σ ^ (n + 1)) x.1
    rw [ih, pow_succ']
    rfl

private theorem sigmaOnRange_pow_prime {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    sigmaOnRange σ ^ p = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (((sigmaOnRange σ) ^ p) x).1 = x.1
  rw [sigmaOnRange_pow, hσ]
  rfl

private theorem normOnRange_eq_zero {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    norm p (sigmaOnRange σ) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  have hx : norm p σ x.1 = 0 := by
    obtain ⟨a, ha⟩ := x.2
    rw [← ha]
    exact congrArg (fun f : AddMonoid.End A => f a)
      (norm_mul_difference p σ hσ)
  have hsum : (norm p (sigmaOnRange σ) x).1 = norm p σ x.1 := by
    simp only [norm]
    induction (Finset.range p) using Finset.induction with
    | empty => rfl
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      change (((sigmaOnRange σ) ^ i) x).1 +
          ((∑ j ∈ s, (sigmaOnRange σ) ^ j) x).1 =
        (σ ^ i) x.1 + ((∑ j ∈ s, σ ^ j) x.1)
      rw [sigmaOnRange_pow]
      exact congrArg ((σ ^ i) x.1 + ·) ih
  change (norm p (sigmaOnRange σ) x).1 = 0
  rw [hsum, hx]

private noncomputable def cycloAction {A : Type*} [AddCommGroup A]
    (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    AdjoinRoot (Polynomial.cyclotomic p ℤ) →+* AddMonoid.End (σ - 1).range := by
  letI : Fact p.Prime := ⟨hp⟩
  let s := sigmaOnRange σ
  let i : ℤ →+* AddMonoid.End (σ - 1).range := Int.castRingHom _
  have hi : ∀ a : ℤ, Commute (i a) s := by
    intro a
    change Commute (a : AddMonoid.End (σ - 1).range) s
    exact Commute.intCast_left
  let ev := Polynomial.eval₂RingHom' i s hi
  have hphi : ev (Polynomial.cyclotomic p ℤ) = 0 := by
    rw [Polynomial.cyclotomic_prime, map_sum]
    have hX : ev Polynomial.X = s := by
      simp only [ev, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]
    simpa only [map_pow, hX, norm, s] using normOnRange_eq_zero p σ hσ
  refine Ideal.Quotient.lift _ ev ?_
  intro g hg
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hg
  rw [hy, map_mul, hphi, zero_mul]

private theorem cycloAction_root {A : Type*} [AddCommGroup A]
    (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    cycloAction p hp σ hσ (AdjoinRoot.root (Polynomial.cyclotomic p ℤ)) =
      sigmaOnRange σ := by
  change Polynomial.eval₂ (Int.castRingHom _)
    (sigmaOnRange σ) Polynomial.X = sigmaOnRange σ
  simp only [Polynomial.eval₂_X]

private theorem root_primitive (p : ℕ) (hp : p.Prime) :
    let R := AdjoinRoot (Polynomial.cyclotomic p ℤ)
    IsPrimitiveRoot (AdjoinRoot.root (Polynomial.cyclotomic p ℤ) : R) p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsDomain (AdjoinRoot (Polynomial.cyclotomic p ℤ)) :=
    AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible hp.pos).prime
  letI : CharZero (AdjoinRoot (Polynomial.cyclotomic p ℤ)) := by
    exact charZero_of_injective_algebraMap (R := ℤ)
      (AdjoinRoot.of.injective_of_degree_ne_zero
        (by simpa [Polynomial.degree_cyclotomic] using hp.ne_zero))
  exact (Polynomial.isRoot_cyclotomic_iff_charZero hp.pos).1 (by
    convert AdjoinRoot.isRoot_root (Polynomial.cyclotomic p ℤ) using 1
    rw [Polynomial.map_cyclotomic])

private theorem prime_associated_sub_one_pow {R : Type*}
    [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime)
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    Associated (p : R) ((ζ - 1) ^ (p - 1)) := by
  let n := p - 1
  have hn : n + 1 = p := Nat.sub_add_cancel hp.one_le
  have hprod :
      Associated (∏ k ∈ Finset.range n, (ζ ^ (k + 1) - 1))
        (∏ k ∈ Finset.range n, (ζ - 1)) := by
    apply Associated.prod
    intro k hk
    have hklt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      dsimp [n] at this
      omega
    have hkp : (k + 1).Coprime p :=
      (Nat.coprime_of_lt_prime (by omega) hklt hp).symm
    exact (hζ.associated_sub_one_pow_sub_one_of_coprime hkp).symm
  have hsign : IsUnit ((-1 : R) ^ n) := isUnit_neg_one.pow n
  have hprod' : Associated
      ((-1 : R) ^ n * ∏ k ∈ Finset.range n, (ζ ^ (k + 1) - 1))
      ((ζ - 1) ^ n) := by
    apply (associated_unit_mul_left _ _ hsign).trans
    simpa only [Finset.prod_const, Finset.card_range] using hprod
  have hζn : IsPrimitiveRoot ζ (n + 1) := by simpa only [hn] using hζ
  have hvalue := hζn.prod_pow_sub_one_eq_order
  have hpval : (-1 : R) ^ n * ∏ k ∈ Finset.range n, (ζ ^ (k + 1) - 1) =
      (p : R) := by
    exact hvalue.trans (by simpa using congrArg (fun m : ℕ => (m : R)) hn)
  rw [← hpval]
  simpa only [n] using hprod'

private theorem cyclo_prime_associated (p : ℕ) (hp : p.Prime) :
    let R := AdjoinRoot (Polynomial.cyclotomic p ℤ)
    Associated (p : R)
      ((AdjoinRoot.root (Polynomial.cyclotomic p ℤ) - 1) ^ (p - 1)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsDomain (AdjoinRoot (Polynomial.cyclotomic p ℤ)) :=
    AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible hp.pos).prime
  exact prime_associated_sub_one_pow hp (root_primitive p hp)

private theorem associated_p_difference_on_range {A : Type*} [AddCommGroup A]
    (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End A) (hσ : σ ^ p = 1) :
    Associated (p : AddMonoid.End (σ - 1).range)
      ((sigmaOnRange σ - 1) ^ (p - 1)) := by
  let act := cycloAction p hp σ hσ
  have h := (cyclo_prime_associated p hp).map act
  simpa only [act, map_natCast, map_pow, map_sub, map_one, cycloAction_root]
    using h

private theorem associated_end_range_kernel {B : Type*} [AddCommGroup B]
    (f g : AddMonoid.End B) (h : Associated f g) :
    f.range = g.range ∧ Nat.card f.ker = Nat.card g.ker := by
  obtain ⟨u, hu⟩ := h
  have hright (x : B) : u.val (u.inv x) = x := by
    have hh := congrArg (fun v : AddMonoid.End B => v x) (Units.mul_inv u)
    exact hh
  have hleft (x : B) : u.inv (u.val x) = x := by
    have hh := congrArg (fun v : AddMonoid.End B => v x) (Units.inv_mul u)
    exact hh
  have huSurj : Function.Surjective (u : AddMonoid.End B) := by
    intro x
    exact ⟨u.inv x, hright x⟩
  have hg : g = f * u.val := hu.symm
  constructor
  · rw [hg]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := huSurj x
      exact ⟨z, by change f (u.val z) = f x; rw [hz]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨u.val x, rfl⟩
  · let e : g.ker ≃ f.ker := {
      toFun := fun x => ⟨u.val x.1, by
        change f (u.val x.1) = 0
        change (f * u.val) x.1 = 0
        rw [hu]
        exact x.2⟩
      invFun := fun y => ⟨u.inv y.1, by
        change g (u.inv y.1) = 0
        rw [hg]
        change f (u.val (u.inv y.1)) = 0
        rw [hright]
        exact y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact hleft x.1
      right_inv := by
        intro y
        apply Subtype.ext
        exact hright y.1 }
    exact (Nat.card_congr e).symm

private theorem finite_pmul_kernel {B : Type*} [AddCommGroup B]
    (p : ℕ) (hq : Q0pDefined p B) : Finite (pmul p B).ker := by
  letI := hq.2
  have e : qModule (pmul p B) (0 : B →+ B) ≃ (pmul p B).ker := by
    convert (QuotientAddGroup.quotientBot (G := (pmul p B).ker)).toEquiv
    simp
  exact Finite.of_equiv _ e

private theorem finite_difference_kernel_on_range {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    Finite ((sigmaOnRange σ - 1 : AddMonoid.End (σ - 1).range).ker) := by
  let I : AddSubgroup A := (σ - 1).range
  let s := sigmaOnRange σ
  letI : Finite (pmul p I).ker :=
    finite_pmul_kernel p (Q0pDefined_range p (σ - 1) hqA)
  let emb : (s - 1).ker → (pmul p I).ker := fun x => ⟨x.1, by
    have hx : x.1 ∈ fixedSubgroup s := x.2
    have hn := norm_apply_fixed p s ⟨x.1, hx⟩
    rw [normOnRange_eq_zero p σ hσ] at hn
    change (0 : AddMonoid.End I) x.1 = p • x.1 at hn
    exact hn.symm⟩
  exact Finite.of_injective emb (by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : (pmul p I).ker => (z : I)) hxy))

private theorem difference_on_range_eq {A : Type*} [AddCommGroup A]
    (σ : AddMonoid.End A) :
    sigmaOnRange σ - 1 =
      (σ - 1).rangeRestrict.comp (σ - 1).range.subtype := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rfl

private theorem fixed_exact_range {A : Type*} [AddCommGroup A]
    (σ : AddMonoid.End A) :
    Function.Exact (fixedSubgroup σ).subtype (σ - 1).rangeRestrict := by
  intro x
  constructor
  · intro hx
    have hdx : (σ - 1) x = 0 := congrArg Subtype.val hx
    exact ⟨⟨x, hdx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact y.property

private theorem q0p_fixed_and_mul {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A)
    (hqA : Q0pDefined p A) :
    Q0pDefined p ↥(fixedSubgroup σ) ∧
      q0p p A = q0p p ↥(fixedSubgroup σ) * q0p p ↥(σ - 1).range := by
  let F : AddSubgroup A := fixedSubgroup σ
  let I : AddSubgroup A := (σ - 1).range
  let i : F →+ A := F.subtype
  let π : A →+ I := (σ - 1).rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective
  have hπ : Function.Surjective π := (σ - 1).rangeRestrict_surjective
  have he : Function.Exact i π := fixed_exact_range σ
  have hzF : (0 : F →+ F).comp (pmul p F) = 0 ∧
      (pmul p F).comp (0 : F →+ F) = 0 := by
    constructor <;> ext x <;> simp
  have hzA : (0 : A →+ A).comp (pmul p A) = 0 ∧
      (pmul p A).comp (0 : A →+ A) = 0 := by
    constructor <;> ext x <;> simp
  have hzI : (0 : I →+ I).comp (pmul p I) = 0 ∧
      (pmul p I).comp (0 : I →+ I) = 0 := by
    constructor <;> ext x <;> simp
  have hif : i.comp (0 : F →+ F) = (0 : A →+ A).comp i := by ext x; simp
  have hig : i.comp (pmul p F) = (pmul p A).comp i := by
    ext x
    rfl
  have hπf : π.comp (0 : A →+ A) = (0 : I →+ I).comp π := by ext x; simp
  have hπg : π.comp (pmul p A) = (pmul p I).comp π := by
    ext x
    exact (σ - 1).map_nsmul x p
  have hqI : Q0pDefined p I := Q0pDefined_range p (σ - 1) hqA
  have hresult := (NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.statement
      i π hi hπ he
      (0 : F →+ F) (pmul p F)
      (0 : A →+ A) (pmul p A)
      (0 : I →+ I) (pmul p I)
      hzF hzA hzI hif hig hπf hπg).2.2 hqA hqI
  exact hresult

private theorem q0Defined_of_finite {B : Type*} [AddCommGroup B]
    (f : AddMonoid.End B) (hc : Finite (B ⧸ f.range))
    (hk : Finite f.ker) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined f := by
  letI := hc
  letI := hk
  have e0 : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule
      (0 : B →+ B) f ≃ B ⧸ f.range := by
    let e : (0 : B →+ B).ker ≃+ B :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by simp⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => rfl
        map_add' := fun x y => rfl }
    have he : (f.range.addSubgroupOf (0 : B →+ B).ker).map e.toAddMonoidHom =
        f.range := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨x, rfl⟩
        exact ⟨⟨f x, by simp⟩, ⟨x, rfl⟩, rfl⟩
    exact (QuotientAddGroup.congr _ _ e he).toEquiv
  have e1 : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule
      f (0 : B →+ B) ≃ f.ker := by
    convert (QuotientAddGroup.quotientBot (G := f.ker)).toEquiv
    simp
  exact ⟨Finite.of_equiv _ e0.symm, Finite.of_equiv _ e1.symm⟩

private theorem finite_coker_pmul {B : Type*} [AddCommGroup B]
    (p : ℕ) (hq : Q0pDefined p B) :
    Finite (B ⧸ (pmul p B).range) := by
  letI := hq.1
  let e : (0 : B →+ B).ker ≃+ B :=
    { toFun := fun x => x.1
      invFun := fun y => ⟨y, by simp⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => rfl
      map_add' := fun x y => rfl }
  have he : ((pmul p B).range.addSubgroupOf (0 : B →+ B).ker).map e.toAddMonoidHom =
      (pmul p B).range := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · rintro ⟨x, rfl⟩
      exact ⟨⟨pmul p B x, by simp⟩, ⟨x, rfl⟩, rfl⟩
  let eqv := QuotientAddGroup.congr _ _ e he
  exact Finite.of_equiv _ eqv.toEquiv

private theorem finite_ker_of_associated {B : Type*} [AddCommGroup B]
    (f g : AddMonoid.End B) (h : Associated f g) [Finite f.ker] :
    Finite g.ker := by
  obtain ⟨u, hu⟩ := h
  let emb : g.ker → f.ker := fun x => ⟨u.val x.1, by
    change f (u.val x.1) = 0
    change (f * u.val) x.1 = 0
    rw [hu]
    exact x.2⟩
  have hinj : Function.Injective emb := by
    intro x y hxy
    apply Subtype.ext
    have heq : u.val x.1 = u.val y.1 :=
      congrArg (fun z : f.ker => (z : B)) hxy
    have hi : Function.Injective u.val := by
      intro a b hab
      have ha := congrArg (fun v : AddMonoid.End B => v a) (Units.inv_mul u)
      have hb := congrArg (fun v : AddMonoid.End B => v b) (Units.inv_mul u)
      exact ha.symm.trans ((congrArg u.inv hab).trans hb)
    exact hi heq
  exact Finite.of_injective emb hinj

private theorem q0Defined_associated {B : Type*} [AddCommGroup B]
    (f g : AddMonoid.End B) (h : Associated f g)
    (hf : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined f) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined g := by
  have hfc : Finite (B ⧸ f.range) := by
    letI := hf.1
    let e : (0 : B →+ B).ker ≃+ B :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by simp⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => rfl
        map_add' := fun x y => rfl }
    have he : (f.range.addSubgroupOf (0 : B →+ B).ker).map e.toAddMonoidHom =
        f.range := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨x, rfl⟩
        exact ⟨⟨f x, by simp⟩, ⟨x, rfl⟩, rfl⟩
    exact Finite.of_equiv _ (QuotientAddGroup.congr _ _ e he).toEquiv
  have hfk : Finite f.ker := by
    letI := hf.2
    have e : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule
        f (0 : B →+ B) ≃ f.ker := by
      convert (QuotientAddGroup.quotientBot (G := f.ker)).toEquiv
      simp
    exact Finite.of_equiv _ e
  have hgc : Finite (B ⧸ g.range) := by
    rw [← (associated_end_range_kernel f g h).1]
    exact hfc
  letI := hfk
  exact q0Defined_of_finite g hgc (finite_ker_of_associated f g h)

private theorem q0_eq_index_kernel {B : Type*} [AddCommGroup B]
    (f : AddMonoid.End B) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 f =
      (f.range.index : ℚ) / Nat.card f.ker := by
  have hc : Nat.card (NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule 0 f) =
      f.range.index := by
    change f.range.relIndex (0 : B →+ B).ker = _
    simp
  have hk : Nat.card (NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule f 0) =
      Nat.card f.ker := by
    change (0 : B →+ B).range.relIndex f.ker = _
    simp
  simp only [NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0,
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q, hc, hk]

private theorem q0_associated {B : Type*} [AddCommGroup B]
    (f g : AddMonoid.End B) (h : Associated f g) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 f =
      NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 g := by
  rw [q0_eq_index_kernel, q0_eq_index_kernel]
  obtain ⟨hr, hk⟩ := associated_end_range_kernel f g h
  rw [hr, hk]

private theorem q0p_eq_q0 {B : Type*} [AddCommGroup B] (p : ℕ) :
    q0p p B = NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (pmul p B) := rfl

private theorem q0Defined_power_le {B : Type*} [AddCommGroup B]
    (f : AddMonoid.End B) {k n : ℕ} (hkn : k ≤ n)
    (hn : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (f ^ n)) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (f ^ k) := by
  have hnc : Finite (B ⧸ (f ^ n).range) := by
    letI := hn.1
    let e : (0 : B →+ B).ker ≃+ B :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by simp⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => rfl
        map_add' := fun x y => rfl }
    have he : ((f ^ n).range.addSubgroupOf (0 : B →+ B).ker).map e.toAddMonoidHom =
        (f ^ n).range := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨x, rfl⟩
        exact ⟨⟨(f ^ n) x, by simp⟩, ⟨x, rfl⟩, rfl⟩
    exact Finite.of_equiv _ (QuotientAddGroup.congr _ _ e he).toEquiv
  have hnk : Finite (f ^ n).ker := by
    letI := hn.2
    have e : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.qModule
        (f ^ n) (0 : B →+ B) ≃ (f ^ n).ker := by
      convert (QuotientAddGroup.quotientBot (G := (f ^ n).ker)).toEquiv
      simp
    exact Finite.of_equiv _ e
  have hle : (f ^ n).range ≤ (f ^ k).range := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨(f ^ (n - k)) x, ?_⟩
    change (f ^ k * f ^ (n - k)) x = (f ^ n) x
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hkc : Finite (B ⧸ (f ^ k).range) := by
    letI := hnc
    let qm : B ⧸ (f ^ n).range →+ B ⧸ (f ^ k).range :=
      QuotientAddGroup.map _ _ (AddMonoidHom.id B) hle
    have hsurj : Function.Surjective qm := by
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H x => exact ⟨QuotientAddGroup.mk x, rfl⟩
    exact Finite.of_surjective qm hsurj
  have hkk : Finite (f ^ k).ker := by
    letI := hnk
    let emb : (f ^ k).ker → (f ^ n).ker := fun x => ⟨x.1, by
      change (f ^ n) x.1 = 0
      rw [← Nat.sub_add_cancel hkn, pow_add]
      change (f ^ (n - k)) ((f ^ k) x.1) = 0
      have hx : (f ^ k) x.1 = 0 := x.2
      rw [hx, map_zero]⟩
    exact Finite.of_injective emb (by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : (f ^ n).ker => (z : B)) hxy))
  exact q0Defined_of_finite (f ^ k) hkc hkk

private theorem q0_power {B : Type*} [AddCommGroup B]
    (f : AddMonoid.End B) (n : ℕ)
    (hn : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (f ^ n)) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (f ^ n) =
      NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, q0_eq_index_kernel]
    have hr : (1 : AddMonoid.End B).range = ⊤ := by
      ext x
      simp only [AddMonoidHom.mem_range]
      exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
    have hk : (1 : AddMonoid.End B).ker = ⊥ := by
      ext x
      change (1 : AddMonoid.End B) x = 0 ↔ x = 0
      rfl
    rw [hr, hk, AddSubgroup.index_top]
    simp
  | succ n ih =>
    have hn' : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (f ^ n) :=
      q0Defined_power_le f (Nat.le_succ n) hn
    have hf : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined f := by
      simpa only [pow_one] using q0Defined_power_le f (Nat.succ_le_succ (Nat.zero_le n)) hn
    have hcomm : (f ^ n).comp f = f.comp (f ^ n) := by
      change (f ^ n) * f = f * (f ^ n)
      rw [← pow_succ, ← pow_succ']
    have hmul := NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.statement
      (f ^ n) f hcomm (by simpa only [pow_succ'] using hn) hf hn'
    change NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (f * f ^ n) =
      _ at hmul
    rw [pow_succ', hmul, ih hn']
    exact (pow_succ' _ _).symm

private theorem q0p_range_eq_difference_power {A : Type*} [AddCommGroup A]
    (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    q0p p ↥(σ - 1).range =
      NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0
        (sigmaOnRange σ - 1) ^ (p - 1) := by
  let I : AddSubgroup A := (σ - 1).range
  let d : AddMonoid.End I := sigmaOnRange σ - 1
  have hpm : pmul p I = (p : AddMonoid.End I) := by
    apply AddMonoidHom.ext
    intro x
    rfl
  have hassoc : Associated (p : AddMonoid.End I) (d ^ (p - 1)) := by
    exact associated_p_difference_on_range p hp σ hσ
  have hqp : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (pmul p I) :=
    q0Defined_of_finite _
      (finite_coker_pmul p (Q0pDefined_range p (σ - 1) hqA))
      (finite_pmul_kernel p (Q0pDefined_range p (σ - 1) hqA))
  have hqd : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.Q0Defined (d ^ (p - 1)) :=
    q0Defined_associated _ _ (by simpa only [← hpm] using hassoc) hqp
  calc
    q0p p ↥(σ - 1).range =
        NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (pmul p I) := q0p_eq_q0 p
    _ = NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (d ^ (p - 1)) :=
      q0_associated _ _ (by simpa only [← hpm] using hassoc)
    _ = _ := q0_power d (p - 1) hqd

private theorem herbrand_range_data {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    HerbrandDefined p (sigmaOnRange σ) ∧
    herbrand p (sigmaOnRange σ) =
      (NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (sigmaOnRange σ - 1))⁻¹ := by
  let I : AddSubgroup A := (σ - 1).range
  let s : AddMonoid.End I := sigmaOnRange σ
  let d : AddMonoid.End I := s - 1
  have hn : norm p s = 0 := normOnRange_eq_zero p σ hσ
  have hfc : Finite (I ⧸ d.range) := by
    simpa only [I, d, s, difference_on_range_eq] using
      finite_range_mod_difference p σ hσ hqA
  have hfk : Finite d.ker := finite_difference_kernel_on_range p σ hσ hqA
  have hH0 : Finite (H0 p s) := by
    change Finite (↥(s - 1).ker ⧸
      ((norm p s).range.addSubgroupOf (s - 1).ker))
    rw [hn]
    letI := hfk
    convert Finite.of_equiv _
      (QuotientAddGroup.quotientBot (G := d.ker)).toEquiv.symm using 1
    dsimp only [d]
    congr 1
    ext x
    simp only [AddSubgroup.mem_bot]
    change (x : I) ∈ (0 : AddMonoid.End I).range ↔ x = 0
    constructor
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      change (0 : AddMonoid.End I) y = x.1 at hy
      simpa using hy.symm
    · intro hx
      refine ⟨0, ?_⟩
      change (0 : AddMonoid.End I) (0 : I) = x.1
      simpa using congrArg Subtype.val hx.symm
  have hH1 : Finite (Hneg1 p s) := by
    change Finite (↥(norm p s).ker ⧸
      ((s - 1).range.addSubgroupOf (norm p s).ker))
    rw [hn]
    let e : (0 : AddMonoid.End I).ker ≃+ I :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, rfl⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => rfl
        map_add' := fun x y => rfl }
    have he : (d.range.addSubgroupOf (0 : AddMonoid.End I).ker).map e.toAddMonoidHom =
        d.range := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨x, rfl⟩
        exact ⟨⟨d x, rfl⟩, ⟨x, rfl⟩, rfl⟩
    exact Finite.of_equiv _ (QuotientAddGroup.congr _ _ e he).toEquiv.symm
  constructor
  · exact ⟨hH0, hH1⟩
  · have hc0 : Nat.card (H0 p s) = Nat.card d.ker := by
      change (norm p s).range.relIndex (s - 1).ker = _
      rw [hn]
      have hz : (0 : AddMonoid.End I).range = ⊥ := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          change (0 : AddMonoid.End I) y = x at hy
          simpa using hy.symm
        · intro hx
          exact ⟨0, by simpa using hx.symm⟩
      rw [hz]
      simpa only [d] using (AddSubgroup.relIndex_bot_left (s - 1).ker)
    have hc1 : Nat.card (Hneg1 p s) = d.range.index := by
      change (s - 1).range.relIndex (norm p s).ker = _
      rw [hn]
      have hz : (0 : AddMonoid.End I).ker = ⊤ := by
        ext x
        change (0 : AddMonoid.End I) x = 0 ↔ True
        simp
      rw [hz]
      simpa only [d] using (AddSubgroup.relIndex_top_right (s - 1).range)
    rw [herbrand, hc0, hc1, q0_eq_index_kernel]
    change (Nat.card d.ker : ℚ) / d.range.index =
      ((d.range.index : ℚ) / Nat.card d.ker)⁻¹
    rw [inv_div]

private theorem norm_equivariant {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y]
    (p : ℕ) (sX : AddMonoid.End X) (sY : AddMonoid.End Y)
    (h : X →+ Y) (hs : h.comp sX = sY.comp h) :
    h.comp (norm p sX) = (norm p sY).comp h := by
  have hpow (n : ℕ) : h.comp (sX ^ n) = (sY ^ n).comp h := by
    induction n with
    | zero => ext x; rfl
    | succ n ih =>
      apply AddMonoidHom.ext
      intro x
      rw [pow_succ', pow_succ']
      change h (sX ((sX ^ n) x)) = sY ((sY ^ n) (h x))
      have hx := congrArg (fun f : X →+ Y => f ((sX ^ n) x)) hs
      change h (sX ((sX ^ n) x)) = sY (h ((sX ^ n) x)) at hx
      rw [hx]
      exact congrArg sY (congrArg (fun f : X →+ Y => f x) ih)
  have hsum (t : Finset ℕ) :
      h.comp (∑ i ∈ t, sX ^ i) = (∑ i ∈ t, sY ^ i).comp h := by
    induction t using Finset.induction with
    | empty =>
      apply AddMonoidHom.ext
      intro x
      change h (0 : X) = (0 : AddMonoid.End Y) (h x)
      rw [map_zero]
      rfl
    | @insert i t hit iht =>
      simp only [Finset.sum_insert hit]
      apply AddMonoidHom.ext
      intro x
      change h ((sX ^ i) x + (∑ j ∈ t, sX ^ j) x) =
        (sY ^ i) (h x) + (∑ j ∈ t, sY ^ j) (h x)
      rw [map_add]
      exact congrArg₂ (· + ·)
        (congrArg (fun f : X →+ Y => f x) (hpow i))
        (congrArg (fun f : X →+ Y => f x) iht)
  exact hsum (Finset.range p)

private theorem difference_equivariant {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y]
    (sX : AddMonoid.End X) (sY : AddMonoid.End Y)
    (h : X →+ Y) (hs : h.comp sX = sY.comp h) :
    h.comp (sX - 1) = (sY - 1).comp h := by
  ext x
  have hx := congrArg (fun f : X →+ Y => f x) hs
  change h (sX x) = sY (h x) at hx
  change h (sX x - x) = sY (h x) - h x
  rw [map_sub, hx]

private theorem norm_one_eq_pmul {B : Type*} [AddCommGroup B] (p : ℕ) :
    norm p (1 : AddMonoid.End B) = pmul p B := by
  apply AddMonoidHom.ext
  intro x
  simp only [norm, one_pow, Finset.sum_const, Finset.card_range]
  change (p : AddMonoid.End B) x = p • x
  induction p with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ]
    change ((n : AddMonoid.End B) + 1) x = (n + 1) • x
    change (n : AddMonoid.End B) x + x = (n + 1) • x
    rw [ih]
    rw [add_nsmul]
    simp

private theorem herbrand_one_data {B : Type*} [AddCommGroup B]
    (p : ℕ) (hq : Q0pDefined p B) :
    HerbrandDefined p (1 : AddMonoid.End B) ∧
      herbrand p (1 : AddMonoid.End B) = q0p p B := by
  have hn := norm_one_eq_pmul (B := B) p
  have hd : ((1 : AddMonoid.End B) - 1) = 0 := sub_self _
  constructor
  · change Finite (↥((1 : AddMonoid.End B) - 1).ker ⧸
        (norm p 1).range.addSubgroupOf ((1 : AddMonoid.End B) - 1).ker) ∧
      Finite (↥(norm p 1).ker ⧸
        ((1 : AddMonoid.End B) - 1).range.addSubgroupOf (norm p 1).ker)
    rw [hd, hn]
    exact hq
  · change (Nat.card (↥((1 : AddMonoid.End B) - 1).ker ⧸
        (norm p 1).range.addSubgroupOf ((1 : AddMonoid.End B) - 1).ker) : ℚ) /
      Nat.card (↥(norm p 1).ker ⧸
        ((1 : AddMonoid.End B) - 1).range.addSubgroupOf (norm p 1).ker) = q0p p B
    rw [hd, hn]
    rfl

private theorem herbrand_mul_fixed_range {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    HerbrandDefined p σ ∧
    herbrand p σ = q0p p ↥(fixedSubgroup σ) *
      herbrand p (sigmaOnRange σ) := by
  let F : AddSubgroup A := fixedSubgroup σ
  let I : AddSubgroup A := (σ - 1).range
  let i : F →+ A := F.subtype
  let π : A →+ I := (σ - 1).rangeRestrict
  let sI : AddMonoid.End I := sigmaOnRange σ
  have hiσ : i.comp (1 : AddMonoid.End F) = σ.comp i := by
    apply AddMonoidHom.ext
    intro x
    have hx := x.property
    change σ (x : A) - x = 0 at hx
    change (x : A) = σ x
    exact (sub_eq_zero.mp hx).symm
  have hπσ : π.comp σ = sI.comp π := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change (σ - 1) (σ x) = σ ((σ - 1) x)
    have h : (σ - 1) * σ = σ * (σ - 1) := by noncomm_ring
    exact congrArg (fun f : AddMonoid.End A => f x) h
  have hiD := difference_equivariant (1 : AddMonoid.End F) σ i hiσ
  have hiN := norm_equivariant p (1 : AddMonoid.End F) σ i hiσ
  have hπD := difference_equivariant σ sI π hπσ
  have hπN := norm_equivariant p σ sI π hπσ
  have hzF : ((1 : AddMonoid.End F) - 1).comp (norm p 1) = 0 ∧
      (norm p 1).comp ((1 : AddMonoid.End F) - 1) = 0 := by
    have hdF : ((1 : AddMonoid.End F) - 1) = 0 := sub_self _
    constructor
    · change (((1 : AddMonoid.End F) - 1) * norm p (1 : AddMonoid.End F)) = 0
      rw [hdF, zero_mul]
    · change (norm p (1 : AddMonoid.End F) * ((1 : AddMonoid.End F) - 1)) = 0
      rw [hdF, mul_zero]
  have hzA : (σ - 1).comp (norm p σ) = 0 ∧
      (norm p σ).comp (σ - 1) = 0 := by
    exact ⟨difference_mul_norm p σ hσ, norm_mul_difference p σ hσ⟩
  have hzI : (sI - 1).comp (norm p sI) = 0 ∧
      (norm p sI).comp (sI - 1) = 0 := by
    exact ⟨difference_mul_norm p sI (sigmaOnRange_pow_prime p σ hσ),
      norm_mul_difference p sI (sigmaOnRange_pow_prime p σ hσ)⟩
  have hqF := (q0p_fixed_and_mul p σ hqA).1
  have hF := herbrand_one_data p hqF
  have hI := herbrand_range_data p σ hσ hqA
  have hres := (NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.statement
      i π Subtype.val_injective (σ - 1).rangeRestrict_surjective
      (fixed_exact_range σ)
      ((1 : AddMonoid.End F) - (1 : AddMonoid.End F)) (norm p (1 : AddMonoid.End F))
      (σ - (1 : AddMonoid.End A)) (norm p σ)
      (sI - (1 : AddMonoid.End I)) (norm p sI)
      hzF hzA hzI hiD hiN hπD hπN).1 hF.1 hI.1
  constructor
  · exact hres.1
  · have hFq : NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q
        ((1 : AddMonoid.End F) - 1) (norm p 1) = q0p p ↥F := hF.2
    change NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q (σ - 1) (norm p σ) =
        q0p p ↥F *
          NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q (sI - 1) (norm p sI)
    calc
      _ = NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q
            ((1 : AddMonoid.End F) - 1) (norm p 1) *
            NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q (sI - 1) (norm p sI) := hres.2
      _ = _ := congrArg (· * NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.q (sI - 1) (norm p sI)) hFq

private theorem q0p_ne_zero {B : Type*} [AddCommGroup B]
    (p : ℕ) (hq : Q0pDefined p B) : q0p p B ≠ 0 := by
  letI := hq.1
  letI := hq.2
  unfold q0p
  apply div_ne_zero
  · exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  · exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)

private theorem q0_difference_ne_zero {A : Type*} [AddCommGroup A]
    (p : ℕ) (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (sigmaOnRange σ - 1) ≠ 0 := by
  let I : AddSubgroup A := (σ - 1).range
  let d : AddMonoid.End I := sigmaOnRange σ - 1
  have hc : Finite (I ⧸ d.range) := by
    simpa only [I, d, difference_on_range_eq] using
      finite_range_mod_difference p σ hσ hqA
  have hk : Finite d.ker := finite_difference_kernel_on_range p σ hσ hqA
  rw [q0_eq_index_kernel]
  apply div_ne_zero
  · letI := hc
    exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hc⟩)
  · letI := hk
    exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hk⟩)

/-- **IV.§7, Exercise 3** (p. 315). "Let `G` be a cyclic group of prime order
`p`, and let `A` be a `G`-module such that `q_{0,p}(A)` is defined. Show that
`h(G,A)^{p−1} = q_{0,p}(A^G)^p / q_{0,p}(A)`."

(The book's hint: use the exact sequence `0 → A^G → A → A^{σ−1} → 0`, and show
that `ℤ[G]/ℤN ≅ ℤ[ζ]` for `ζ` a primitive `p`-th root of unity, in which
`p = (σ−1)^{p−1}ε` for a unit `ε`.)

The `G`-module `A` is encoded by the generator's action `σ : AddMonoid.End A`
with `σ ^ p = 1`. Implicit in the displayed equation — and asserted here — is
that `h(G,A)` and `q_{0,p}(A^G)` are also defined. -/
theorem statement (p : ℕ) (hp : p.Prime)
    {A : Type*} [AddCommGroup A] (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    HerbrandDefined p σ ∧
    Q0pDefined p ↥(fixedSubgroup σ) ∧
    herbrand p σ ^ (p - 1) = q0p p ↥(fixedSubgroup σ) ^ p / q0p p A := by
  obtain ⟨hqF, hqmul⟩ := q0p_fixed_and_mul p σ hqA
  obtain ⟨hhA, hhmul⟩ := herbrand_mul_fixed_range p σ hσ hqA
  have hhI := (herbrand_range_data p σ hσ hqA).2
  have hpI := q0p_range_eq_difference_power p hp σ hσ hqA
  have hF0 : q0p p ↥(fixedSubgroup σ) ≠ 0 := q0p_ne_zero p hqF
  have hD0 : NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0
      (sigmaOnRange σ - 1) ≠ 0 := q0_difference_ne_zero p σ hσ hqA
  refine ⟨hhA, hqF, ?_⟩
  rw [hhmul, hhI, hqmul, hpI]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  let qF : ℚ := q0p p ↥(fixedSubgroup σ)
  let qD : ℚ := NT0291_ProofSupport_Ex2.Sec7.IV_7_ex2.q0 (sigmaOnRange σ - 1)
  change (qF * qD⁻¹) ^ (p - 1) = qF ^ p / (qF * qD ^ (p - 1))
  have hpow : qF ^ p = qF ^ (p - 1) * qF := by
    calc
      qF ^ p = qF ^ ((p - 1) + 1) := congrArg (qF ^ ·) hp1
      _ = qF ^ (p - 1) * qF := pow_succ _ _
  rw [hpow, mul_pow, inv_pow]
  have hF' : qF ≠ 0 := hF0
  have hD' : qD ≠ 0 := hD0
  field_simp [hF', hD']

end IV_7_ex3

end Sec7

end Neukirch_ANT_IV_7_Ex3

/- Exercise 3 supplies the Herbrand formula; the following lemmas evaluate its
   two `q0p` terms for number-field unit groups. -/
namespace NT0292Q
open Neukirch_ANT_IV_7_Ex3.Sec7.IV_7_ex3
open NumberField NumberField.InfinitePlace


private theorem q0p_card {B : Type*} [AddCommGroup B] (p : ℕ) :
    q0p p B = ((pmul p B).range.index : ℚ) / Nat.card (pmul p B).ker := by
  have hc : Nat.card (qModule (0 : B →+ B) (pmul p B)) =
      (pmul p B).range.index := by
    change (pmul p B).range.relIndex (0 : B →+ B).ker = _
    simp
  have hk : Nat.card (qModule (pmul p B) (0 : B →+ B)) =
      Nat.card (pmul p B).ker := by
    change (0 : B →+ B).range.relIndex (pmul p B).ker = _
    simp
  simp only [q0p, hc, hk]

private theorem q0p_finite {B : Type*} [AddCommGroup B] [Finite B] (p : ℕ) :
    Q0pDefined p B ∧ q0p p B = 1 := by
  have hdef : Q0pDefined p B := ⟨inferInstance, inferInstance⟩
  refine ⟨hdef, ?_⟩
  rw [q0p_card]
  have hker := (pmul p B).ker.card_mul_index
  rw [AddSubgroup.index_ker] at hker
  have hrange := (pmul p B).range.card_mul_index
  have hcard : (pmul p B).range.index = Nat.card (pmul p B).ker := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (pmul p B).range))
    calc
      Nat.card (pmul p B).range * (pmul p B).range.index = Nat.card B := hrange
      _ = Nat.card (pmul p B).ker * Nat.card (pmul p B).range := hker.symm
      _ = Nat.card (pmul p B).range * Nat.card (pmul p B).ker := Nat.mul_comm _ _
  rw [hcard]
  have : (Nat.card (pmul p B).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := (pmul p B).ker)).ne'
  exact div_self this

private theorem q0p_free {B : Type*} [AddCommGroup B]
    [Module.Free ℤ B] [Module.Finite ℤ B]
    (p : ℕ) (hp : p ≠ 0) :
    Q0pDefined p B ∧ q0p p B = (p : ℚ) ^ Module.finrank ℤ B := by
  letI : NeZero p := ⟨hp⟩
  have hrange : (pmul p B).range =
      (LinearMap.range (LinearMap.lsmul ℤ B (p : ℤ))).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      simp [pmul]
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      simp [pmul]
  have hquot : Finite (B ⧸ (pmul p B).range) := by
    rw [hrange]
    change Finite (ModN B p)
    infer_instance
  have hindex : (pmul p B).range.index ≠ 0 := by
    letI := hquot
    letI : (pmul p B).range.FiniteIndex :=
      AddSubgroup.finiteIndex_of_finite_quotient
    exact AddSubgroup.FiniteIndex.index_ne_zero
  have hfirst : Finite (qModule (0 : B →+ B) (pmul p B)) := by
    letI : (pmul p B).range.IsFiniteRelIndex (0 : B →+ B).ker :=
      AddSubgroup.IsFiniteRelIndex.mk (by simpa using hindex)
    infer_instance
  have hker : (pmul p B).ker = ⊥ := by
    letI : IsAddTorsionFree B := IsAddTorsionFree.of_isTorsionFree ℤ B
    ext b
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
    change p • b = 0 ↔ b = 0
    simp [hp]
  have hsecond : Finite (qModule (pmul p B) (0 : B →+ B)) := by
    change Finite (↥(pmul p B).ker ⧸
      ((0 : B →+ B).range.addSubgroupOf (pmul p B).ker))
    rw [hker]
    infer_instance
  refine ⟨⟨hfirst, hsecond⟩, ?_⟩
  rw [q0p_card, hker]
  simp only [Nat.card_unique, Nat.cast_one, div_one]
  have hcard : (pmul p B).range.index = Nat.card (ModN B p) := by
    rw [hrange]
    rfl
  rw [hcard, ModN.natCard_eq]
  norm_cast

private theorem q0p_units (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p ≠ 0) :
    Q0pDefined p (Additive (𝓞 K)ˣ) ∧
      q0p p (Additive (𝓞 K)ˣ) =
        (p : ℚ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) := by
  let T := NumberField.Units.torsion K
  let A := Additive T
  let B := Additive (𝓞 K)ˣ
  let C := Additive ((𝓞 K)ˣ ⧸ T)
  let i : A →+ B := MonoidHom.toAdditive T.subtype
  let π : B →+ C := MonoidHom.toAdditive (QuotientGroup.mk' T)
  have hi : Function.Injective i := by
    intro a b h
    exact Subtype.ext (congrArg Additive.toMul h)
  have hπ : Function.Surjective π := by
    intro c
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective T c.toMul
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hexact : Function.Exact i π := by
    intro b
    constructor
    · intro hb
      have ht : b.toMul ∈ T := (QuotientGroup.eq_one_iff b.toMul).mp hb
      exact ⟨Additive.ofMul ⟨b.toMul, ht⟩, rfl⟩
    · rintro ⟨a, ha⟩
      rw [← ha]
      change (QuotientGroup.mk' T) a.toMul = 1
      exact (QuotientGroup.eq_one_iff (a.toMul : (𝓞 K)ˣ)).mpr a.toMul.property
  letI : Module ℤ C := AddCommGroup.toIntModule C
  letI : Module.Free ℤ C := Module.Free.of_basis (NumberField.Units.basisModTorsion K)
  letI : Module.Finite ℤ C := Module.Finite.of_basis (NumberField.Units.basisModTorsion K)
  have hT : Q0pDefined p A ∧ q0p p A = 1 := q0p_finite p
  have hC : Q0pDefined p C ∧ q0p p C =
      (p : ℚ) ^ Module.finrank ℤ C := q0p_free p hp
  have h := (NT0291_ProofSupport_Ex1.Sec7.IV_7_ex1.statement
    i π hi hπ hexact
    (0 : A →+ A) (pmul p A)
    (0 : B →+ B) (pmul p B)
    (0 : C →+ C) (pmul p C)
    (by simp) (by simp) (by simp)
    (by ext; rfl) (by apply AddMonoidHom.ext; intro x; exact map_nsmul i p x)
    (by ext; rfl) (by apply AddMonoidHom.ext; intro x; exact map_nsmul π p x)).1
  obtain ⟨hB, hprod⟩ := h hT.1 hC.1
  refine ⟨hB, ?_⟩
  have hq : q0p p B = q0p p A * q0p p C := hprod
  rw [hT.2, one_mul, hC.2] at hq
  have hrank : Module.finrank ℤ C = nrRealPlaces K + nrComplexPlaces K - 1 := by
    change Module.finrank ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) = _
    rw [NumberField.Units.rank_modTorsion]
    simp [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [hrank] at hq
  exact hq

private theorem q0p_congr {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (p : ℕ) (e : B ≃+ C) : q0p p B = q0p p C := by
  have hrange : (pmul p B).range.map e.toAddMonoidHom = (pmul p C).range := by
    ext c
    constructor
    · rintro ⟨b, ⟨b', rfl⟩, rfl⟩
      exact ⟨e b', by simp [pmul]⟩
    · rintro ⟨c', rfl⟩
      obtain ⟨b, rfl⟩ := e.surjective c'
      exact ⟨p • b, ⟨b, rfl⟩, by simp [pmul]⟩
  have hindex : (pmul p B).range.index = (pmul p C).range.index := by
    rw [← hrange]
    exact ((pmul p B).range.index_map_equiv e).symm
  have hker : Nat.card (pmul p B).ker = Nat.card (pmul p C).ker := by
    let ek : (pmul p B).ker ≃ (pmul p C).ker :=
      { toFun := fun b => ⟨e b.val, by
          have hb := b.property
          change p • b.val = 0 at hb
          change p • e b.val = 0
          calc
            p • e b.val = e (p • b.val) := (map_nsmul e p b.val).symm
            _ = e 0 := congrArg e hb
            _ = 0 := map_zero e⟩
        invFun := fun c => ⟨e.symm c.val, by
          have hc := c.property
          change p • c.val = 0 at hc
          change p • e.symm c.val = 0
          calc
            p • e.symm c.val = e.symm (p • c.val) := (map_nsmul e.symm p c.val).symm
            _ = e.symm 0 := congrArg e.symm hc
            _ = 0 := map_zero e.symm⟩
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    exact Nat.card_congr ek
  rw [q0p_card, q0p_card, hindex, hker]

end NT0292Q

namespace NT0292Scratch

open NumberField NumberField.InfinitePlace

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]


omit [NumberField K] [NumberField L] in
private theorem generator_pow_degree (p : ℕ) (hdeg : Module.finrank K L = p)
    (σ : L ≃ₐ[K] L) : σ ^ p = 1 := by
  have hcard : Nat.card (L ≃ₐ[K] L) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  rw [← hcard]
  exact pow_card_eq_one' (x := σ)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
private theorem fixed_generator_iff_fixed_all
    (σ : L ≃ₐ[K] L) (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (x : L) : σ x = x ↔ ∀ τ : L ≃ₐ[K] L, τ x = x := by
  constructor
  · intro hx τ
    have hst : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) x := by
      change σ x = x
      exact hx
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) x :=
      Subgroup.zpowers_le.mpr hst
    have hτ := hle (hσ τ)
    exact hτ
  · intro h
    exact h σ

omit [NumberField K] [NumberField L] in
private theorem integral_fixed_descent
    (x : 𝓞 L) (hx : ∀ τ : L ≃ₐ[K] L, τ (x : L) = x) :
    ∃ y : 𝓞 K, NumberField.RingOfIntegers.mapRingHom (algebraMap K L) y = x := by
  obtain ⟨k, hk⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (x : L)).mpr hx
  have hkint : IsIntegral ℤ k := by
    apply (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective K L)).mp
    rw [hk]
    exact x.property
  refine ⟨⟨k, hkint⟩, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  exact hk

private noncomputable def unitsEnd (σ : L ≃ₐ[K] L) :
    AddMonoid.End (Additive (𝓞 L)ˣ) :=
  MonoidHom.toAdditive
    (Units.mapEquiv (galRestrict (𝓞 K) K L (𝓞 L) σ).toRingEquiv.toMulEquiv).toMonoidHom

omit [NumberField L] [FiniteDimensional K L] in
private theorem unitsEnd_apply_field (σ : L ≃ₐ[K] L)
    (u : (𝓞 L)ˣ) :
    ((unitsEnd K L σ (Additive.ofMul u)).toMul.val : L) = σ (u.val : L) := by
  change (galRestrict (𝓞 K) K L (𝓞 L) σ u.val : L) = σ (u.val : L)
  exact algebraMap_galRestrict_apply (𝓞 K) σ u.val

private def unitsMap : (𝓞 K)ˣ →* (𝓞 L)ˣ :=
  Units.map (NumberField.RingOfIntegers.mapRingHom (algebraMap K L))

omit [NumberField K] [NumberField L] [IsGalois K L] in
private theorem unitsMap_injective : Function.Injective (unitsMap K L) := by
  intro u v huv
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  apply FaithfulSMul.algebraMap_injective K L
  exact congrArg (fun w : (𝓞 L)ˣ => (w.val : L)) huv

omit [NumberField L] [FiniteDimensional K L] in
private theorem unitsMap_fixed (σ : L ≃ₐ[K] L) (u : (𝓞 K)ˣ) :
    unitsEnd K L σ (Additive.ofMul (unitsMap K L u)) =
      Additive.ofMul (unitsMap K L u) := by
  change (unitsEnd K L σ (Additive.ofMul (unitsMap K L u))).toMul = unitsMap K L u
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  change ((unitsEnd K L σ (Additive.ofMul (unitsMap K L u))).toMul.val : L) =
    ((unitsMap K L u).val : L)
  rw [unitsEnd_apply_field]
  change σ (algebraMap K L (u.val : K)) = algebraMap K L (u.val : K)
  exact σ.commutes _

omit [NumberField L] [FiniteDimensional K L] in
private theorem fixed_unit_inverse_field (σ : L ≃ₐ[K] L)
    (u : (𝓞 L)ˣ)
    (hu : unitsEnd K L σ (Additive.ofMul u) = Additive.ofMul u) :
    σ (u.val : L) = (u.val : L) ∧ σ (u.inv : L) = (u.inv : L) := by
  have huv : σ (u.val : L) = (u.val : L) := by
    have hh := congrArg (fun x : Additive (𝓞 L)ˣ => (x.toMul.val : L)) hu
    change ((unitsEnd K L σ (Additive.ofMul u)).toMul.val : L) = (u.val : L) at hh
    rwa [unitsEnd_apply_field] at hh
  refine ⟨huv, ?_⟩
  have hmul : (u.val : L) * (u.inv : L) = 1 := by
    exact congrArg (fun x : 𝓞 L => (x : L)) (Units.mul_inv u)
  have hmap := congrArg σ hmul
  simp only [map_mul, map_one, huv] at hmap
  have hne : (u.val : L) ≠ 0 := by
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
  exact (mul_left_cancel₀ hne (hmul.trans hmap.symm)).symm

omit [NumberField L] in
private theorem unitsMap_surjective_fixed (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (u : (𝓞 L)ˣ)
    (hu : unitsEnd K L σ (Additive.ofMul u) = Additive.ofMul u) :
    ∃ v : (𝓞 K)ˣ, unitsMap K L v = u := by
  obtain ⟨huv, hui⟩ := fixed_unit_inverse_field K L σ u hu
  obtain ⟨a, ha⟩ := integral_fixed_descent K L u.val
    ((fixed_generator_iff_fixed_all K L σ hσ _).mp huv)
  obtain ⟨b, hb⟩ := integral_fixed_descent K L u.inv
    ((fixed_generator_iff_fixed_all K L σ hσ _).mp hui)
  have hab : a * b = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    apply FaithfulSMul.algebraMap_injective K L
    have hh : NumberField.RingOfIntegers.mapRingHom (algebraMap K L) (a * b) = 1 := by
      rw [map_mul, ha, hb]
      exact Units.mul_inv u
    change (algebraMap K L) ((a * b : 𝓞 K) : K) =
      (algebraMap K L) ((1 : 𝓞 K) : K)
    simpa only [RingOfIntegers.mapRingHom_apply, map_one] using
      congrArg (fun z : 𝓞 L => (z : L)) hh
  let v : (𝓞 K)ˣ := ⟨a, b, hab, by simpa [mul_comm] using hab⟩
  refine ⟨v, ?_⟩
  apply Units.ext
  exact ha

private noncomputable def fixedUnitsMap (σ : L ≃ₐ[K] L) :
    Additive (𝓞 K)ˣ →+ ↥(AddMonoidHom.ker (unitsEnd K L σ - 1)) :=
  (MonoidHom.toAdditive (unitsMap K L)).codRestrict _ (fun a => by
    change (unitsEnd K L σ - 1) (Additive.ofMul (unitsMap K L a.toMul)) = 0
    change unitsEnd K L σ (Additive.ofMul (unitsMap K L a.toMul)) -
      Additive.ofMul (unitsMap K L a.toMul) = 0
    exact sub_eq_zero.mpr (unitsMap_fixed K L σ a.toMul))

omit [NumberField L] in
private theorem fixedUnitsMap_bijective (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Function.Bijective (fixedUnitsMap K L σ) := by
  constructor
  · intro a b h
    have hh := unitsMap_injective K L (congrArg
      (fun z : ↥(AddMonoidHom.ker (unitsEnd K L σ - 1)) => z.val.toMul) h)
    exact congrArg Additive.ofMul hh
  · intro a
    have ha : unitsEnd K L σ a.val = a.val := by
      have hh := a.property
      change (unitsEnd K L σ - 1) a.val = 0 at hh
      change unitsEnd K L σ a.val - a.val = 0 at hh
      exact sub_eq_zero.mp hh
    obtain ⟨v, hv⟩ := unitsMap_surjective_fixed K L σ hσ a.val.toMul ha
    refine ⟨Additive.ofMul v, ?_⟩
    apply Subtype.ext
    exact congrArg Additive.ofMul hv

private noncomputable def fixedUnitsEquiv (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Additive (𝓞 K)ˣ ≃+ ↥(AddMonoidHom.ker (unitsEnd K L σ - 1)) :=
  AddEquiv.ofBijective (fixedUnitsMap K L σ) (fixedUnitsMap_bijective K L σ hσ)

omit [NumberField L] [FiniteDimensional K L] in
private theorem unitsEnd_pow_apply_field (σ : L ≃ₐ[K] L) (n : ℕ)
    (u : (𝓞 L)ˣ) :
    (((((unitsEnd K L σ) ^ n) (Additive.ofMul u)).toMul.val : L)) =
      (σ ^ n) (u.val : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (unitsEnd K L σ) n, pow_succ' σ n]
    change ((unitsEnd K L σ
      ((unitsEnd K L σ ^ n) (Additive.ofMul u))).toMul.val : L) =
      σ ((σ ^ n) (u.val : L))
    have hstep := unitsEnd_apply_field K L σ
      (((unitsEnd K L σ) ^ n) (Additive.ofMul u)).toMul
    change ((unitsEnd K L σ
      ((unitsEnd K L σ ^ n) (Additive.ofMul u))).toMul.val : L) =
      σ (((((unitsEnd K L σ) ^ n) (Additive.ofMul u)).toMul.val : L)) at hstep
    rw [hstep, ih]

omit [NumberField L] in
private theorem unitsEnd_pow_degree (p : ℕ) (hdeg : Module.finrank K L = p)
    (σ : L ≃ₐ[K] L) : (unitsEnd K L σ) ^ p = 1 := by
  apply AddMonoidHom.ext
  intro a
  change (((unitsEnd K L σ) ^ p) a).toMul = a.toMul
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  change (((((unitsEnd K L σ) ^ p) a).toMul.val : L)) = (a.toMul.val : L)
  have h := unitsEnd_pow_apply_field K L σ p a.toMul
  simpa [generator_pow_degree K L p hdeg σ] using h

end NT0292Scratch
namespace Neukirch_ANT_IV_7_Ex4




namespace Sec7

namespace IV_7_ex4

open NumberField NumberField.InfinitePlace

section HerbrandMachinery

variable (n : ℕ) {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B)

/-- The norm `N_G = 1 + τ + ⋯ + τ^{n−1}` (duplicated locally from exercise 3). -/
noncomputable def norm : AddMonoid.End B := ∑ i ∈ Finset.range n, τ ^ i

/-- The fixed module `B^G = ker(τ − 1)` (duplicated locally). -/
noncomputable abbrev fixedSubgroup : AddSubgroup B := AddMonoidHom.ker (τ - 1)

/-- `{}_{N_G}B = ker N_G` (duplicated locally). -/
noncomputable abbrev normKernel : AddSubgroup B := AddMonoidHom.ker (norm n τ)

/-- `H⁰(G,B) = B^G / N_G B` (duplicated locally). -/
noncomputable abbrev H0 : Type _ :=
  ↥(fixedSubgroup τ) ⧸ ((AddMonoidHom.range (norm n τ)).addSubgroupOf (fixedSubgroup τ))

/-- `H⁻¹(G,B) = ker N_G / (τ − 1)B` (duplicated locally). -/
noncomputable abbrev Hneg1 : Type _ :=
  ↥(normKernel n τ) ⧸ ((AddMonoidHom.range (τ - 1)).addSubgroupOf (normKernel n τ))

/-- Both orders `#H⁰`, `#H⁻¹` are finite (duplicated locally). -/
def HerbrandDefined : Prop := Finite (H0 n τ) ∧ Finite (Hneg1 n τ)

/-- The Herbrand quotient `h(G,B) = #H⁰(G,B)/#H⁻¹(G,B)` (duplicated locally). -/
noncomputable def herbrand : ℚ :=
  (Nat.card (H0 n τ) : ℚ) / (Nat.card (Hneg1 n τ) : ℚ)

end HerbrandMachinery

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The action of `σ ∈ G(L|K)` on the unit group `𝒪_L^*`, written additively:
`σ` restricts to an automorphism of the ring of integers `𝒪_L` (`galRestrict`),
hence induces an automorphism of the unit group `(𝓞 L)ˣ`, viewed as an additive
endomorphism of `Additive (𝓞 L)ˣ`. This makes `𝒪_L^*` a `G(L|K)`-module. -/
noncomputable def unitsEnd [FiniteDimensional K L] (σ : L ≃ₐ[K] L) :
    AddMonoid.End (Additive (𝓞 L)ˣ) :=
  MonoidHom.toAdditive
    (Units.mapEquiv (galRestrict (𝓞 K) K L (𝓞 L) σ).toRingEquiv.toMulEquiv).toMonoidHom

/-- **IV.§7, Exercise 4** (p. 315). "Let `L|K` be a cyclic extension of prime
degree. Using exercise 3, compute the Herbrand quotient of the group of units
`𝒪_L^*` of `L`, viewed as a `G(L|K)`-module."

`L|K` is a Galois extension of number fields of prime degree `p` (hence cyclic),
with `σ` a generator of `G(L|K)`; the module is `𝒪_L^* = (𝓞 L)ˣ` with the
`galRestrict` action. The computation of exercise 3 gives, with Dirichlet's unit
theorem (`q_{0,p}` of a finitely generated abelian group is `p^rank`, and
`(𝒪_L^*)^G = 𝒪_K^*`):

  `h(G, 𝒪_L^*)^{p−1} = q_{0,p}(𝒪_K^*)^p / q_{0,p}(𝒪_L^*)
                      = p^{p·(r_K + s_K − 1) − (r_L + s_L − 1)}`,

where `r, s` denote the numbers of real and complex places. (Equivalently
`h(G, 𝒪_L^*) = p^{d−1}` where `d` is the number of infinite places of `K` that
do not split completely in `L`; the exponent `p·(r_K+s_K−1) − (r_L+s_L−1) =
(p−1)(d−1)` may be negative, e.g. for a totally real cyclic cubic field over
`ℚ`, whence the `ℤ`-exponent.) The statement also asserts that the Herbrand
quotient is defined. -/
theorem statement [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) (hp : p.Prime) (hdeg : Module.finrank K L = p)
    (σ : L ≃ₐ[K] L) (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    HerbrandDefined p (unitsEnd K L σ) ∧
    herbrand p (unitsEnd K L σ) ^ (p - 1) =
      (p : ℚ) ^ ((p : ℤ) * ((nrRealPlaces K : ℤ) + (nrComplexPlaces K : ℤ) - 1)
        - ((nrRealPlaces L : ℤ) + (nrComplexPlaces L : ℤ) - 1)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hqK := NT0292Q.q0p_units K p hp0
  have hqL := NT0292Q.q0p_units L p hp0
  have hσp := NT0292Scratch.unitsEnd_pow_degree K L p hdeg σ
  have hEx3 := Neukirch_ANT_IV_7_Ex3.Sec7.IV_7_ex3.statement
    p hp (unitsEnd K L σ) hσp hqL.1
  have hqF : Neukirch_ANT_IV_7_Ex3.Sec7.IV_7_ex3.q0p p
      ↥(Neukirch_ANT_IV_7_Ex3.Sec7.IV_7_ex3.fixedSubgroup (unitsEnd K L σ)) =
      (p : ℚ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) := by
    calc
      _ = Neukirch_ANT_IV_7_Ex3.Sec7.IV_7_ex3.q0p p (Additive (𝓞 K)ˣ) :=
        (NT0292Q.q0p_congr p (NT0292Scratch.fixedUnitsEquiv K L σ hσ)).symm
      _ = _ := hqK.2
  refine ⟨hEx3.1, ?_⟩
  have hmain := hEx3.2.2
  rw [hqF, hqL.2] at hmain
  have hrK : (1 : ℕ) ≤ nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos_iff.mpr inferInstance
  have hrL : (1 : ℕ) ≤ nrRealPlaces L + nrComplexPlaces L := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos_iff.mpr inferInstance
  have hcK : ((nrRealPlaces K + nrComplexPlaces K - 1 : ℕ) : ℤ) =
      (nrRealPlaces K : ℤ) + (nrComplexPlaces K : ℤ) - 1 := by omega
  have hcL : ((nrRealPlaces L + nrComplexPlaces L - 1 : ℕ) : ℤ) =
      (nrRealPlaces L : ℤ) + (nrComplexPlaces L : ℤ) - 1 := by omega
  calc
    _ = ((p : ℚ) ^ (nrRealPlaces K + nrComplexPlaces K - 1)) ^ p /
        (p : ℚ) ^ (nrRealPlaces L + nrComplexPlaces L - 1) := hmain
    _ = (p : ℚ) ^ ((p : ℤ) * ((nrRealPlaces K : ℤ) + (nrComplexPlaces K : ℤ) - 1)
          - ((nrRealPlaces L : ℤ) + (nrComplexPlaces L : ℤ) - 1)) := by
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
      rw [← hcK, ← hcL]
      rw [zpow_sub₀ hpq, zpow_mul]
      simp only [zpow_natCast]
      ring

end IV_7_ex4

end Sec7

end Neukirch_ANT_IV_7_Ex4
