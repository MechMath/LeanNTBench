import Common.LocalClassField.ConcreteTowerFixedUnits
import Common.LocalClassField.GeneralTateBoundary
import Mathlib.RepresentationTheory.Homological.FiniteCyclic

set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation CategoryTheory
open LeanNTBench.LocalClassField

noncomputable section

theorem map_cyclicGenerator {Q P : Type} [Group Q] [Group P]
    (e : Q ≃* P) (g : Q)
    (hg : ∀ q : Q, q ∈ Subgroup.zpowers g) :
    ∀ p : P, p ∈ Subgroup.zpowers (e g) := by
  intro p
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (e.symm p))
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨n, ?_⟩
  rw [← map_zpow e, hn, e.apply_symm_apply]

section GroupEquiv

variable {R Q P : Type} [CommRing R]
  [CommGroup Q] [CommGroup P] [Fintype Q] [Fintype P]

private theorem res_norm_eq (e : Q ≃* P) (A : Rep R P) :
    let Ares : Rep R Q := Rep.res e.toMonoidHom A
    ModuleCat.ofHom Ares.norm.hom.toLinearMap =
      ModuleCat.ofHom A.norm.hom.toLinearMap := by
  let Ares : Rep R Q := Rep.res e.toMonoidHom A
  apply congrArg ModuleCat.ofHom
  change Representation.norm Ares.ρ = Representation.norm A.ρ
  simp only [Representation.norm]
  exact Fintype.sum_equiv e.toEquiv
    (fun q : Q => Ares.ρ q)
    (fun p : P => A.ρ p) (fun _ => rfl)

def generalNormHomCompSubResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    generalNormHomCompSub (Rep.res e.toMonoidHom A) g ≅
      generalNormHomCompSub A (e g) := by
  let Ares : Rep R Q := Rep.res e.toMonoidHom A
  let i : ModuleCat.of R Ares.V ≅ ModuleCat.of R A.V := Iso.refl _
  refine ShortComplex.isoMk i i i ?_ ?_
  · simpa [Ares, i] using (res_norm_eq e A).symm
  · rfl

def generalSubCompNormHomResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    generalSubCompNormHom (Rep.res e.toMonoidHom A) g ≅
      generalSubCompNormHom A (e g) := by
  let Ares : Rep R Q := Rep.res e.toMonoidHom A
  let i : ModuleCat.of R Ares.V ≅ ModuleCat.of R A.V := Iso.refl _
  refine ShortComplex.isoMk i i i ?_ ?_
  · rfl
  · simpa [Ares, i] using (res_norm_eq e A).symm

def generalNormHomCompSubHomologyResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    (generalNormHomCompSub (Rep.res e.toMonoidHom A) g).homology ≅
      (generalNormHomCompSub A (e g)).homology :=
  ShortComplex.homologyMapIso (generalNormHomCompSubResEquivIso e A g)

def generalSubCompNormHomHomologyResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    (generalSubCompNormHom (Rep.res e.toMonoidHom A) g).homology ≅
      (generalSubCompNormHom A (e g)).homology :=
  ShortComplex.homologyMapIso (generalSubCompNormHomResEquivIso e A g)

end GroupEquiv

section RepresentationIso

variable {R Q : Type} [CommRing R] [CommGroup Q] [Fintype Q]

def generalNormHomCompSubIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    generalNormHomCompSub M g ≅ generalNormHomCompSub N g := by
  let i : ModuleCat.of R M.V ≅ ModuleCat.of R N.V :=
    (forget₂ (Rep R Q) (ModuleCat R)).mapIso e
  refine ShortComplex.isoMk i i i ?_ ?_
  · have h := congrArg
      (fun f : M ⟶ N => ModuleCat.ofHom f.hom.toLinearMap)
      (Rep.norm_comm e.hom)
    simpa [i, Rep.norm] using h
  · have hrep :
        e.hom ≫ (Rep.applyAsHom N g - 𝟙 N) =
          (Rep.applyAsHom M g - 𝟙 M) ≫ e.hom := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, Rep.applyAsHom_comm]
    let F := forget₂ (Rep R Q) (ModuleCat R)
    change F.map e.hom ≫ F.map (Rep.applyAsHom N g - 𝟙 N) =
      F.map (Rep.applyAsHom M g - 𝟙 M) ≫ F.map e.hom
    rw [← F.map_comp, ← F.map_comp, hrep]

def generalSubCompNormHomIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    generalSubCompNormHom M g ≅ generalSubCompNormHom N g := by
  let i : ModuleCat.of R M.V ≅ ModuleCat.of R N.V :=
    (forget₂ (Rep R Q) (ModuleCat R)).mapIso e
  refine ShortComplex.isoMk i i i ?_ ?_
  · have hrep :
        e.hom ≫ (Rep.applyAsHom N g - 𝟙 N) =
          (Rep.applyAsHom M g - 𝟙 M) ≫ e.hom := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, Rep.applyAsHom_comm]
    let F := forget₂ (Rep R Q) (ModuleCat R)
    change F.map e.hom ≫ F.map (Rep.applyAsHom N g - 𝟙 N) =
      F.map (Rep.applyAsHom M g - 𝟙 M) ≫ F.map e.hom
    rw [← F.map_comp, ← F.map_comp, hrep]
  · have h := congrArg
      (fun f : M ⟶ N => ModuleCat.ofHom f.hom.toLinearMap)
      (Rep.norm_comm e.hom)
    simpa [i, Rep.norm] using h

def generalNormHomCompSubHomologyIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    (generalNormHomCompSub M g).homology ≅
      (generalNormHomCompSub N g).homology :=
  ShortComplex.homologyMapIso (generalNormHomCompSubIsoOfRepIso e g)

def generalSubCompNormHomHomologyIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    (generalSubCompNormHom M g).homology ≅
      (generalSubCompNormHom N g).homology :=
  ShortComplex.homologyMapIso (generalSubCompNormHomIsoOfRepIso e g)

end RepresentationIso

end

end LocalClassFieldTheory
