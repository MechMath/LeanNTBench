import Common.LocalClassField.TateBoundary

set_option autoImplicit false

namespace LeanNTBench.LocalClassField

open CategoryTheory

noncomputable section

variable {R G : Type} [CommRing R] [Group G] [Fintype G]

/-- The norm followed by the difference of a specified group element. -/
def generalNormHomCompSub (A : Rep R G) (g : G) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom A.norm.hom.toLinearMap)
    (ModuleCat.ofHom (A.ρ g - LinearMap.id))
    (by
      ext x
      change A.ρ g (A.ρ.norm x) - A.ρ.norm x = 0
      rw [Representation.self_norm_apply]
      simp)

/-- The difference of a specified group element followed by the norm. -/
def generalSubCompNormHom (A : Rep R G) (g : G) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (A.ρ g - LinearMap.id))
    (ModuleCat.ofHom A.norm.hom.toLinearMap)
    (by
      ext x
      simp only [ModuleCat.comp_apply, ModuleCat.ofHom_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      simpa [Rep.norm] using
        congrArg (fun y => y - A.ρ.norm x)
          (Representation.norm_self_apply A.ρ g x))

end

end LeanNTBench.LocalClassField
