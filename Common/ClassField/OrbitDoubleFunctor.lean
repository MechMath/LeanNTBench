import Common.ClassField.Modulation

/-! Concrete orbit-category data for Neukirch IV.6 Exercise 11, pp. 307–308.
Maps are the actual equivariant maps of finite coset spaces. Functoriality
and inverse compatibility are data; extension to arbitrary finite G-sets
is not part of this module. -/
namespace LeanNTBench.ClassField
namespace OrbitFunctor
open CategoryTheory
open Sec6B.IV_6_common
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

abbrev orbit (U : OpenSubgroup G) : BSet G := quotObj G U.toSubgroup U.isOpen

/-- The literal projection of coset spaces. -/
def projection (U V : OpenSubgroup G) (h : U ≤ V) : orbit G U ⟶ orbit G V :=
  ⟨fun q => Quotient.liftOn' q (fun g => (QuotientGroup.mk g : G ⧸ V.toSubgroup))
    (fun _ _ hq => QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hq))),
    fun _ q => by induction q using QuotientGroup.induction_on; rfl⟩

/-- Conjugation preserves open subgroups. -/
def conjugate (s : G) (U : OpenSubgroup G) : OpenSubgroup G where
  carrier := {g | s⁻¹ * g * s ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change s⁻¹ * (a * b) * s ∈ U
    have he : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    rw [he]
    exact U.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change s⁻¹ * a⁻¹ * s ∈ U
    have he : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
    rw [he]
    exact U.inv_mem ha
  isOpen' := U.isOpen.preimage (by fun_prop)

/-- The canonical G-map gU ↦ g s⁻¹ (s U s⁻¹). -/
def conjugation (s : G) (U : OpenSubgroup G) : orbit G U ⟶ orbit G (conjugate G s U) :=
  ⟨fun q => Quotient.liftOn' q
    (fun g => (QuotientGroup.mk (g * s⁻¹) : G ⧸ (conjugate G s U).toSubgroup))
    (fun a b hq => by
      apply QuotientGroup.eq.mpr
      change s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s ∈ U
      have he : s⁻¹ * ((a * s⁻¹)⁻¹ * (b * s⁻¹)) * s = a⁻¹ * b := by group
      rw [he]
      exact QuotientGroup.leftRel_apply.mp hq),
    fun g q => by
      induction q using QuotientGroup.induction_on with | _ x =>
        change QuotientGroup.mk (g * x * s⁻¹) = QuotientGroup.mk (g * (x * s⁻¹))
        rw [mul_assoc]⟩

omit [CompactSpace G] in
theorem conjugate_inf_le (s : G) (U V : OpenSubgroup G) :
    conjugate G s (V ⊓ conjugate G s⁻¹ U) ≤ U := by
  intro x hx
  have h : s * (s⁻¹ * x * s) * s⁻¹ ∈ U := by
    simpa [conjugate] using hx.2
  simpa [mul_assoc] using h

/-- A pair of functors on the actual orbit category, with their common
objects and inverse compatibility on isomorphisms. The latter is the
c-star/c-Res inverse compatibility already required by the previous interface.
Functor laws apply to every equivariant coset map, so equal descriptions
of a projection/conjugation composite cannot receive unrelated operators. -/
structure DoubleFunctor where
  obj : OpenSubgroup G → AddCommGrpCat.{u}
  push : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj U →+ obj V)
  pull : ∀ {U V : OpenSubgroup G}, (orbit G U ⟶ orbit G V) → (obj V →+ obj U)
  push_id : ∀ U, push (𝟙 (orbit G U)) = AddMonoidHom.id _
  pull_id : ∀ U, pull (𝟙 (orbit G U)) = AddMonoidHom.id _
  push_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), push (f ≫ g) = (push g).comp (push f)
  pull_comp : ∀ {U V W : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G W), pull (f ≫ g) = (pull f).comp (pull g)
  inverse : ∀ {U V : OpenSubgroup G} (f : orbit G U ⟶ orbit G V)
    (g : orbit G V ⟶ orbit G U), f ≫ g = 𝟙 _ → g ≫ f = 𝟙 _ → pull f = push g

/-- A finite system of representatives for U\W/V. -/
def IsDoubleCosetRepresentatives (U W V : OpenSubgroup G) (R : Finset G) : Prop :=
  (∀ s ∈ R, s ∈ W) ∧
    ∀ w ∈ W, ∃! s : G, s ∈ R ∧ ∃ a ∈ U, ∃ b ∈ V, w = a * s * b

/-- The book's induction formula, using actual projection and conjugation
maps of coset spaces. This is a hypothesis of the extension exercise. -/
def HasInductionFormula (A : DoubleFunctor G) : Prop :=
  ∀ (U V W : OpenSubgroup G) (hUW : U ≤ W) (hVW : V ≤ W) (R : Finset G),
    IsDoubleCosetRepresentatives G U W V R →
    (A.pull (projection G U W hUW)).comp (A.push (projection G V W hVW)) =
      ∑ s ∈ R,
        (A.push (projection G (conjugate G s (V ⊓ conjugate G s⁻¹ U)) U
          (conjugate_inf_le G s U V))).comp
          ((A.push (conjugation G s (V ⊓ conjugate G s⁻¹ U))).comp
            (A.pull (projection G (V ⊓ conjugate G s⁻¹ U) V inf_le_left)))

/-- Restriction of a modulation is identified with the supplied double
functor, on all orbit morphisms, not just selected presentations of maps. -/
def Extends (A : DoubleFunctor G) (B : GModulation G)
    (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U) : Prop :=
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G U)), e V (B.push f x) = A.push f (e U x)) ∧
  (∀ (U V : OpenSubgroup G) (f : orbit G U ⟶ orbit G V)
    (x : B.obj (orbit G V)), e U (B.pull f x) = A.pull f (e V x))

end OrbitFunctor
end LeanNTBench.ClassField
