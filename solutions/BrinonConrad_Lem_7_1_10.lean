/- @problem
id:          NT-0144
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.7.1.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_7_1_10.lean
status:      in-review
targets:     lem_7_1_10
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/154
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_7_1_10


namespace PAdicHodge.Section07

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

section BrinonConrad_7_1_10

/-- Points over a separable closure separate elements of a finite étale algebra. -/
private theorem etale_points_separate (F Fs A : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [CommRing A] [Algebra F A]
    [Algebra.Etale F A] {a b : A} (hab : a ≠ b) :
    ∃ ψ : A →ₐ[F] Fs, ψ a ≠ ψ b := by
  classical
  obtain ⟨I, hI, Ai, hfield, hAlg, e, hsep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F A).mp inferInstance
  letI : Finite I := hI
  letI (i : I) : Field (Ai i) := hfield i
  letI (i : I) : Algebra F (Ai i) := hAlg i
  have he : e a ≠ e b := fun h ↦ hab (e.injective h)
  have ⟨i, hi⟩ : ∃ i : I, (e a) i ≠ (e b) i := by
    by_contra h
    push Not at h
    exact he (funext h)
  letI : Algebra.IsSeparable F (Ai i) := (hsep i).2
  letI : IsSepClosed Fs := IsSepClosure.sep_closed F
  let ψ : A →ₐ[F] Fs :=
    (IsSepClosed.lift (K := F) (L := Ai i) (M := Fs)).comp
      ((Pi.evalAlgHom F Ai i).comp e.toAlgHom)
  exact ⟨ψ, (IsSepClosed.lift (K := F) (L := Ai i) (M := Fs)).injective.ne hi⟩

/-- An algebra map between finite étale algebras is determined by its maps on points. -/
private theorem etale_points_faithful (F Fs A B : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra.Etale F A] [Algebra.Etale F B]
    (f₁ f₂ : A →ₐ[F] B)
    (h : ∀ ψ : B →ₐ[F] Fs, ψ.comp f₁ = ψ.comp f₂) : f₁ = f₂ := by
  apply AlgHom.ext
  intro a
  by_contra ha
  obtain ⟨ψ, hψ⟩ := etale_points_separate F Fs B ha
  exact hψ (congrArg (fun φ : A →ₐ[F] Fs => φ a) (h ψ))

/-- A finite discrete Galois action factors through one finite Galois subextension. -/
private theorem finite_galois_support (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m) :
    ∃ L : FiniteGaloisIntermediateField F Fs,
      ∀ (g : Fs ≃ₐ[F] Fs), (∀ x : L, g (x : Fs) = (x : Fs)) → ∀ m : M, g • m = m := by
  classical
  let E (m : M) : IntermediateField F Fs := (hdisc m).choose
  have hE (m : M) : FiniteDimensional F (E m) := (hdisc m).choose_spec.1
  let K : IntermediateField F Fs := iSup E
  haveI : FiniteDimensional F K := by
    dsimp [K]
    letI (m : M) : FiniteDimensional F (E m) := hE m
    infer_instance
  let L : FiniteGaloisIntermediateField F Fs := {
    IntermediateField.normalClosure F K Fs with
    finiteDimensional := normalClosure.is_finiteDimensional F K Fs
    isGalois := IsGalois.normalClosure F K Fs }
  refine ⟨L, fun g hg m ↦ ?_⟩
  apply (hdisc m).choose_spec.2 g
  intro x
  exact hg ⟨(x : Fs), (le_trans (le_iSup E m) (IntermediateField.le_normalClosure K)) x.2⟩

/-- The algebra of functions with the Galois equivariance relation. -/
private def equivariantFunctionAlgebra (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] : Subalgebra F (M → Fs) where
  carrier := {f | ∀ (g : Fs ≃ₐ[F] Fs) (m : M), f (g • m) = g (f m)}
  zero_mem' := by
    intro g m
    simp
  one_mem' := by
    intro g m
    simp
  add_mem' := by
    intro f h hf hh g m
    simp [hf g m, hh g m]
  mul_mem' := by
    intro f h hf hh g m
    simp [hf g m, hh g m]
  algebraMap_mem' := by
    intro r g m
    simp

/-- Evaluating an equivariant function gives a separable closure point. -/
private def equivariantFunctionEval (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] (m : M) :
    equivariantFunctionAlgebra F Fs M →ₐ[F] Fs :=
  (Pi.evalAlgHom F (fun _ : M => Fs) m).comp
    (equivariantFunctionAlgebra F Fs M).val

/-- Evaluation is equivariant for the postcomposition action on points. -/
private theorem equivariantFunctionEval_equivariant (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M]
    (g : Fs ≃ₐ[F] Fs) (m : M) :
    equivariantFunctionEval F Fs M (g • m) =
      (g : Fs →ₐ[F] Fs).comp (equivariantFunctionEval F Fs M m) := by
  ext f
  exact f.2 g m

/-- The indicator of a Galois orbit is an equivariant function. -/
private noncomputable def orbitIndicator (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] [DecidableEq M] (m : M) :
    equivariantFunctionAlgebra F Fs M := by
  classical
  let f : M → Fs := fun x => if x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m then 1 else 0
  refine ⟨f, ?_⟩
  intro g x
  have hmem : g • x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m ↔
      x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m := by
    constructor
    · intro h
      have := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
      simpa only [inv_smul_smul] using this
    · exact MulAction.mem_orbit_of_mem_orbit g
  simp [f, hmem]

/-- The orbit indicator evaluates to one at its base point. -/
private theorem orbitIndicator_self (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] [DecidableEq M] (m : M) :
    (orbitIndicator F Fs M m).1 m = 1 := by
  classical
  simp [orbitIndicator, MulAction.mem_orbit_self]

/-- The orbit indicator vanishes outside its orbit. -/
private theorem orbitIndicator_zero (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] [DecidableEq M] (m x : M)
    (hx : x ∉ MulAction.orbit (Fs ≃ₐ[F] Fs) m) :
    (orbitIndicator F Fs M m).1 x = 0 := by
  classical
  simp [orbitIndicator, hx]

/-- Equal evaluation maps imply that their points lie in the same Galois orbit. -/
private theorem eval_eq_implies_same_orbit (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] [DecidableEq M]
    (m x : M) (h : equivariantFunctionEval F Fs M m =
      equivariantFunctionEval F Fs M x) :
    x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m := by
  by_contra hx
  have hval := congrArg (fun ψ : equivariantFunctionAlgebra F Fs M →ₐ[F] Fs =>
    ψ (orbitIndicator F Fs M m)) h
  have h1 : equivariantFunctionEval F Fs M m (orbitIndicator F Fs M m) = 1 :=
    orbitIndicator_self F Fs M m
  have h0 : equivariantFunctionEval F Fs M x (orbitIndicator F Fs M m) = 0 :=
    orbitIndicator_zero F Fs M m x hx
  exact one_ne_zero (h1.symm.trans (hval.trans h0))

/-- Orbit point stabilizers are closed subgroups of the absolute Galois group. -/
private theorem stabilizer_isClosed (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m)
    (m : M) : IsClosed ((MulAction.stabilizer (Fs ≃ₐ[F] Fs) m :
      Subgroup (Fs ≃ₐ[F] Fs)) : Set (Fs ≃ₐ[F] Fs)) := by
  obtain ⟨E, hE, hfix⟩ := hdisc m
  have hsub : E.fixingSubgroup ≤ MulAction.stabilizer (Fs ≃ₐ[F] Fs) m := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    apply hfix
    intro x
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x x.2
  have hopen : IsOpen ((MulAction.stabilizer (Fs ≃ₐ[F] Fs) m :
      Subgroup (Fs ≃ₐ[F] Fs)) : Set (Fs ≃ₐ[F] Fs)) := by
    apply Subgroup.isOpen_mono (H₁ := E.fixingSubgroup)
    · exact hsub
    · exact IntermediateField.fixingSubgroup_isOpen E
  exact (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m).isClosed_of_isOpen hopen

/-- The field fixed by a point stabilizer has exactly that stabilizer. -/
private theorem stabilizer_fixedField (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m)
    (m : M) :
    (IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)).fixingSubgroup =
      MulAction.stabilizer (Fs ≃ₐ[F] Fs) m := by
  let H : ClosedSubgroup (Fs ≃ₐ[F] Fs) := {
    MulAction.stabilizer (Fs ≃ₐ[F] Fs) m with
    isClosed' := stabilizer_isClosed F Fs M hdisc m }
  exact InfiniteGalois.fixingSubgroup_fixedField H

/-- Distinct Galois translates can be separated by a stabilizer-fixed scalar. -/
private theorem fixed_scalar_separates_translate (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m)
    (m : M) (g : Fs ≃ₐ[F] Fs) (hg : g • m ≠ m) :
    ∃ c : IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m),
      g (c : Fs) ≠ (c : Fs) := by
  classical
  let H := MulAction.stabilizer (Fs ≃ₐ[F] Fs) m
  have hgn : g ∉ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [stabilizer_fixedField F Fs M hdisc m]
    simpa [MulAction.mem_stabilizer_iff] using hg
  have ⟨x, hx, hne⟩ : ∃ x : Fs, x ∈ IntermediateField.fixedField H ∧ g x ≠ x := by
    simpa only [IntermediateField.mem_fixingSubgroup_iff, not_forall, Classical.not_imp, exists_prop] using hgn
  exact ⟨⟨x, hx⟩, hne⟩

/-- Fixed-field scalars can be extended equivariantly along their Galois orbit. -/
private noncomputable def orbitScalarFunction (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M]
    (m : M)
    (c : IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)) :
    equivariantFunctionAlgebra F Fs M := by
  classical
  let f : M → Fs := fun x =>
    if hx : x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m then
      Classical.choose hx • (c : Fs)
    else 0
  refine ⟨f, ?_⟩
  intro g x
  by_cases hx : x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m
  · have hgx : g • x ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m :=
      MulAction.mem_orbit_of_mem_orbit g hx
    simp only [f, dif_pos hx, dif_pos hgx]
    let a : Fs ≃ₐ[F] Fs := Classical.choose hx
    let b : Fs ≃ₐ[F] Fs := Classical.choose hgx
    have ha : a • m = x := Classical.choose_spec hx
    have hb : b • m = g • x := Classical.choose_spec hgx
    have hstab : (b⁻¹ * g * a) ∈ MulAction.stabilizer (Fs ≃ₐ[F] Fs) m := by
      rw [MulAction.mem_stabilizer_iff]
      rw [mul_smul, mul_smul, ha, ← hb, inv_smul_smul]
    have hc := (IntermediateField.mem_fixedField_iff (MulAction.stabilizer
      (Fs ≃ₐ[F] Fs) m) (c : Fs)).mp c.2 (b⁻¹ * g * a) hstab
    have hbc : b (c : Fs) = (g * a) (c : Fs) := by
      have := congrArg b hc
      change b (b⁻¹ (g (a (c : Fs)))) = b (c : Fs) at this
      have hcancel : b (b⁻¹ (g (a (c : Fs)))) = g (a (c : Fs)) :=
        b.apply_symm_apply _
      exact this.symm.trans hcancel
    simpa [a, b, AlgEquiv.mul_apply] using hbc
  · have hgx : g • x ∉ MulAction.orbit (Fs ≃ₐ[F] Fs) m := by
      intro h
      apply hx
      have := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
      simpa only [inv_smul_smul] using this
    simp [f, hx, hgx]

/-- A stabilizer-fixed scalar extends to a function taking that value at its base point. -/
private theorem orbitScalarFunction_self (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M]
    (m : M)
    (c : IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)) :
    (orbitScalarFunction F Fs M m c).1 m = (c : Fs) := by
  classical
  unfold orbitScalarFunction
  simp only [MulAction.mem_orbit_self, dif_pos]
  let g : Fs ≃ₐ[F] Fs := Classical.choose (MulAction.mem_orbit_self m)
  have hg : g • m = m := Classical.choose_spec (MulAction.mem_orbit_self m)
  have hmem : g ∈ MulAction.stabilizer (Fs ≃ₐ[F] Fs) m :=
    MulAction.mem_stabilizer_iff.mpr hg
  exact (IntermediateField.mem_fixedField_iff _ _).mp c.2 g hmem

/-- The extension of a scalar vanishes outside the orbit of its base point. -/
private theorem orbitScalarFunction_zero (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M]
    (m x : M)
    (c : IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m))
    (hx : x ∉ MulAction.orbit (Fs ≃ₐ[F] Fs) m) :
    (orbitScalarFunction F Fs M m c).1 x = 0 := by
  classical
  simp [orbitScalarFunction, hx]

/-- A function's value at a point is fixed by that point's stabilizer. -/
private theorem equivariantFunctionEval_mem_fixedField (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (m : M) (f : equivariantFunctionAlgebra F Fs M) :
    f.1 m ∈ IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hgm : g • m = m := MulAction.mem_stabilizer_iff.mp hg
  exact (f.2 g m).symm.trans (congrArg f.1 hgm)

/-- Evaluation onto a stabilizer's fixed field is surjective. -/
private theorem equivariantFunctionEval_surjective_fixedField (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs]
    [MulAction (Fs ≃ₐ[F] Fs) M] (m : M) :
    ∀ c : IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m),
      ∃ f : equivariantFunctionAlgebra F Fs M, f.1 m = (c : Fs) := by
  intro c
  exact ⟨orbitScalarFunction F Fs M m c, orbitScalarFunction_self F Fs M m c⟩

/-- Stabilizer fixed fields of a finite discrete action are finite over the base. -/
private theorem stabilizer_fixedField_finite (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m)
    (m : M) :
    FiniteDimensional F (IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)) := by
  let K : IntermediateField F Fs := IntermediateField.fixedField
    (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)
  have hfix : K.fixingSubgroup = MulAction.stabilizer (Fs ≃ₐ[F] Fs) m :=
    stabilizer_fixedField F Fs M hdisc m
  apply (InfiniteGalois.isOpen_iff_finite K).mp
  rw [hfix]
  exact Subgroup.isOpen_mono (H₁ := (hdisc m).choose.fixingSubgroup)
    (by
      have hfixE := (hdisc m).choose_spec.2
      have hsub : (hdisc m).choose.fixingSubgroup ≤ MulAction.stabilizer (Fs ≃ₐ[F] Fs) m := by
        intro g hg
        rw [MulAction.mem_stabilizer_iff]
        apply hfixE
        intro x
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x x.2
      exact hsub)
    (by
      letI : FiniteDimensional F (hdisc m).choose := (hdisc m).choose_spec.1
      exact IntermediateField.fixingSubgroup_isOpen (hdisc m).choose)

/-- Stabilizer fixed fields are separable over the base. -/
private theorem stabilizer_fixedField_separable (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs]
    [MulAction (Fs ≃ₐ[F] Fs) M] (m : M) :
    Algebra.IsSeparable F (IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) m)) :=
  Algebra.isSeparable_tower_bot_of_isSeparable F _ Fs

/-- The finite orbit space is the index type for the product decomposition. -/
private theorem finite_orbitSpace (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [Finite M] [MulAction (Fs ≃ₐ[F] Fs) M] :
    Finite (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) := by
  letI : Setoid M := MulAction.orbitRel (Fs ≃ₐ[F] Fs) M
  exact Finite.of_surjective (Quotient.mk' : M →
    MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) Quotient.mk'_surjective

/-- The product of fixed fields attached to Galois orbits. -/
private abbrev orbitFieldProduct (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] :=
  (ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) →
    IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)

/-- Evaluation on orbit representatives defines an algebra map into the product. -/
private noncomputable def equivariantToOrbitProduct (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] :
    equivariantFunctionAlgebra F Fs M →ₐ[F] orbitFieldProduct F Fs M := by
  let φ (ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) :
      equivariantFunctionAlgebra F Fs M →ₐ[F]
        IntermediateField.fixedField
          (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out) :=
    (equivariantFunctionEval F Fs M ω.out).codRestrict
      (IntermediateField.fixedField
        (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)).toSubalgebra
      (fun f => equivariantFunctionEval_mem_fixedField F Fs M ω.out f)
  exact Pi.algHom F (fun ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M =>
    IntermediateField.fixedField (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)) φ

/-- The map to the product of orbit fixed fields is injective. -/
private theorem equivariantToOrbitProduct_injective (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs]
    [MulAction (Fs ≃ₐ[F] Fs) M] :
    Function.Injective (equivariantToOrbitProduct F Fs M) := by
  intro f h heq
  apply Subtype.ext
  funext m
  let ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M := Quotient.mk'' m
  have hω : ω.out ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) m := by
    letI : Setoid M := MulAction.orbitRel (Fs ≃ₐ[F] Fs) M
    have hm : m ∈ MulAction.orbit (Fs ≃ₐ[F] Fs) ω.out := by
      change MulAction.orbitRel (Fs ≃ₐ[F] Fs) M m ω.out
      apply Quotient.eq''.mp
      exact (Quotient.out_eq' ω).symm
    exact MulAction.mem_orbit_symm.mp hm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hω
  have hv := congrArg (fun z : orbitFieldProduct F Fs M => (z ω : Fs)) heq
  have hval : f.1 ω.out = h.1 ω.out := by
    simpa only [equivariantToOrbitProduct, Pi.algHom_apply,
      equivariantFunctionEval, AlgHom.comp_apply] using hv
  rw [← hg, f.2 g m, h.2 g m] at hval
  exact g.injective hval

/-- A scalar extended from one orbit vanishes on a different orbit representative. -/
private theorem orbitScalarFunction_other (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M]
    (ω η : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) (h : ω ≠ η)
    (c : IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)) :
    (orbitScalarFunction F Fs M ω.out c).1 η.out = 0 := by
  apply orbitScalarFunction_zero
  intro hmem
  have hq : ω.out ∈ η.orbit := by
    rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out η (by
      intro x
      exact Quotient.out_eq' x)]
    exact MulAction.mem_orbit_symm.mp hmem
  have heq := (MulAction.orbitRel.Quotient.mem_orbit).mp hq
  exact h (by simpa only [Quotient.out_eq'] using heq)

/-- Every tuple of stabilizer-fixed scalars comes from an equivariant function. -/
private theorem equivariantToOrbitProduct_surjective (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M] :
    Function.Surjective (equivariantToOrbitProduct F Fs M) := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) :=
    finite_orbitSpace F Fs M
  letI : Fintype (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) :=
    Fintype.ofFinite _
  intro p
  let f : equivariantFunctionAlgebra F Fs M :=
    ∑ ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M,
      orbitScalarFunction F Fs M ω.out (p ω)
  refine ⟨f, ?_⟩
  funext η
  apply Subtype.ext
  change (equivariantFunctionEval F Fs M η.out) f = (p η : Fs)
  simp only [f, map_sum]
  rw [Finset.sum_eq_single η]
  · exact orbitScalarFunction_self F Fs M η.out (p η)
  · intro ω _ hω
    exact orbitScalarFunction_other F Fs M ω η hω (p ω)
  · intro hη
    exact (hη (Finset.mem_univ η)).elim

/-- Equivariant functions are the finite product of their orbit stabilizer fixed fields. -/
private noncomputable def equivariantOrbitAlgEquiv (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M] :
    equivariantFunctionAlgebra F Fs M ≃ₐ[F] orbitFieldProduct F Fs M :=
  AlgEquiv.ofBijective (equivariantToOrbitProduct F Fs M)
    ⟨equivariantToOrbitProduct_injective F Fs M,
      equivariantToOrbitProduct_surjective F Fs M⟩

/-- The equivariant function algebra is finite étale over the ground field. -/
private theorem equivariantFunction_etale (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m) :
    Algebra.Etale F (equivariantFunctionAlgebra F Fs M) := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) :=
    finite_orbitSpace F Fs M
  let K (ω : MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) : Type _ :=
    IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)
  letI : ∀ ω, Algebra.IsSeparable F (K ω) := fun ω =>
    stabilizer_fixedField_separable F Fs M ω.out
  letI : ∀ ω, FiniteDimensional F (K ω) := fun ω =>
    stabilizer_fixedField_finite F Fs M hdisc ω.out
  letI : ∀ ω, Algebra.Etale F (K ω) := fun ω =>
    ⟨Algebra.FormallyEtale.of_isSeparable F (K ω),
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  haveI : Algebra.Etale F (orbitFieldProduct F Fs M) := inferInstance
  exact Algebra.Etale.of_equiv (equivariantOrbitAlgEquiv F Fs M).symm

/-- Evaluation maps distinguish distinct points of a finite discrete Galois set. -/
private theorem equivariantFunctionEval_injective (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M] [DecidableEq M]
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
      ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m) :
    Function.Injective (equivariantFunctionEval F Fs M) := by
  intro m x h
  by_contra hmx
  have hOrbit := eval_eq_implies_same_orbit F Fs M m x h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hOrbit
  have hgm : g • m ≠ m := by
    rw [hg]
    exact Ne.symm hmx
  obtain ⟨c, hc⟩ := fixed_scalar_separates_translate F Fs M hdisc m g hgm
  let f := orbitScalarFunction F Fs M m c
  have hf : f.1 m = (c : Fs) := orbitScalarFunction_self F Fs M m c
  have hfx : f.1 x = g (f.1 m) := by
    rw [← hg]
    exact f.2 g m
  have heval := congrArg (fun ψ : equivariantFunctionAlgebra F Fs M →ₐ[F] Fs => ψ f) h
  exact hc (by simpa only [equivariantFunctionEval, AlgHom.comp_apply] using
    (hf.symm.trans (heval.trans (hfx.trans (congrArg g hf)))).symm)

/-- An equivariant function has values in the common finite Galois extension. -/
private theorem equivariantFunction_values_finite (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (L : FiniteGaloisIntermediateField F Fs)
    (hL : ∀ (g : Fs ≃ₐ[F] Fs), (∀ x : L, g (x : Fs) = (x : Fs)) →
      ∀ m : M, g • m = m)
    (f : equivariantFunctionAlgebra F Fs M) (m : M) :
    f.1 m ∈ (L : IntermediateField F Fs) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (L : IntermediateField F Fs)]
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hfix : ∀ x : L, g (x : Fs) = (x : Fs) := fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x x.2
  rw [← f.2 g m, hL g hfix m]

/-- The equivariant function algebra is finite dimensional over the base field. -/
private theorem equivariantFunction_finite (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [IsSepClosure F Fs] [Finite M]
    [MulAction (Fs ≃ₐ[F] Fs) M]
    (L : FiniteGaloisIntermediateField F Fs)
    (hL : ∀ (g : Fs ≃ₐ[F] Fs), (∀ x : L, g (x : Fs) = (x : Fs)) →
      ∀ m : M, g • m = m) :
    FiniteDimensional F (equivariantFunctionAlgebra F Fs M) := by
  classical
  let T : equivariantFunctionAlgebra F Fs M →ₗ[F] M → L := {
    toFun := fun f m => ⟨f.1 m, equivariantFunction_values_finite F Fs M L hL f m⟩
    map_add' := by
      intro f h
      funext m
      apply Subtype.ext
      rfl
    map_smul' := by
      intro r f
      funext m
      apply Subtype.ext
      rfl }
  exact FiniteDimensional.of_injective T (by
    intro f h heq
    apply Subtype.ext
    funext m
    exact congrArg (fun v : M → L => (v m : Fs)) heq)

/-- Each point of the equivariant-function algebra is determined by values on a finite field. -/
private theorem equivariantFunction_reduced (F Fs M : Type*) [Field F] [Field Fs]
    [Algebra F Fs] [MulAction (Fs ≃ₐ[F] Fs) M] :
    IsReduced (equivariantFunctionAlgebra F Fs M) :=
  isReduced_of_injective (equivariantFunctionAlgebra F Fs M).val Subtype.val_injective

/-- An algebra map from a finite product into a field factors through one coordinate. -/
private theorem algHom_pi_field_factor (F T : Type*) (I : Type*)
    [CommRing F] [Field T] [Algebra F T] [Finite I]
    (K : I → Type*) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)]
    (φ : (∀ i, K i) →ₐ[F] T) :
    ∃ i : I, ∃ ψ : K i →ₐ[F] T,
      φ = ψ.comp (Pi.evalAlgHom F K i) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have hsum : ∑ i : I, φ (Pi.single i (1 : K i)) = 1 := by
    rw [← map_sum]
    have hsingle : (∑ i : I, Pi.single i (1 : K i)) = (1 : ∀ i, K i) := by
      funext j
      simp
    rw [hsingle, map_one]
  obtain ⟨i, hi⟩ : ∃ i : I, φ (Pi.single i (1 : K i)) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  have hother : ∀ j : I, j ≠ i → φ (Pi.single j (1 : K j)) = 0 := by
    intro j hj
    have hzero : (Pi.single i (1 : K i) : ∀ i, K i) *
        Pi.single j (1 : K j) = 0 := by
      funext k
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp_all
    have hm := congrArg φ hzero
    rw [map_mul, map_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hi
  have hone : φ (Pi.single i (1 : K i)) = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => hother j hj)
      (fun h => (h (Finset.mem_univ i)).elim)] at hsum
    exact hsum
  let ψ : K i →ₐ[F] T := {
    toFun := fun x => φ (Pi.single i x)
    map_zero' := by simp
    map_one' := hone
    map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [hji]
    map_mul' := by
      intro x y
      rw [← map_mul]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [hji]
    commutes' := by
      intro r
      have hsingle : Pi.single i (algebraMap F (K i) r) =
          (algebraMap F (∀ i, K i) r) * Pi.single i (1 : K i) := by
        funext j
        by_cases hji : j = i
        · subst j; simp
        · simp [hji]
      change φ (Pi.single i (algebraMap F (K i) r)) = algebraMap F T r
      rw [hsingle, map_mul, φ.commutes, hone, mul_one] }
  refine ⟨i, ψ, ?_⟩
  ext p
  change φ p = φ (Pi.single i (p i))
  have hsingle : p * Pi.single i (1 : K i) = Pi.single i (p i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  rw [← hsingle, map_mul, hone, mul_one]

/-- Every separable-closure point of the equivariant-function algebra is evaluation. -/
private theorem equivariantFunctionEval_surjective (F Fs M : Type*)
    [Field F] [Field Fs] [Algebra F Fs] [IsSepClosure F Fs]
    [Finite M] [MulAction (Fs ≃ₐ[F] Fs) M] :
    Function.Surjective (equivariantFunctionEval F Fs M) := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M) :=
    finite_orbitSpace F Fs M
  intro φ
  let e := equivariantOrbitAlgEquiv F Fs M
  obtain ⟨ω, ψ, hfactor⟩ := algHom_pi_field_factor F Fs
    (MulAction.orbitRel.Quotient (Fs ≃ₐ[F] Fs) M)
    (fun ω => IntermediateField.fixedField
      (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out))
    (φ.comp e.symm.toAlgHom)
  let K : IntermediateField F Fs := IntermediateField.fixedField
    (MulAction.stabilizer (Fs ≃ₐ[F] Fs) ω.out)
  haveI : Algebra.IsSeparable K Fs :=
    Algebra.isSeparable_tower_top_of_isSeparable F K Fs
  letI : IsSepClosed Fs := IsSepClosure.sep_closed F
  obtain ⟨γ, hγ⟩ :=
    (IsSepClosed.surjective_restrictDomain_of_isSeparable
      (K := F) (M := Fs) (E := Fs) K) ψ
  let g : Fs ≃ₐ[F] Fs :=
    AlgEquiv.ofBijective γ
      (Normal.toIsAlgebraic.algHom_bijective₂ γ (AlgHom.id F Fs)).1
  refine ⟨g • ω.out, ?_⟩
  rw [equivariantFunctionEval_equivariant]
  apply AlgHom.ext
  intro f
  have hφ : φ f = ψ ((e f) ω) := by
    have hh := congrArg (fun ρ : orbitFieldProduct F Fs M →ₐ[F] Fs => ρ (e f)) hfactor
    simpa [e] using hh
  have hψ : ψ ((e f) ω) = g (f.1 ω.out) := by
    have hγf := congrArg (fun ρ : K →ₐ[F] Fs => ρ ((e f) ω)) hγ
    simpa [e, equivariantOrbitAlgEquiv, equivariantToOrbitProduct,
      equivariantFunctionEval, g] using hγf.symm
  exact (hφ.trans hψ).symm

/-- An equivariant map on the embeddings of a finite separable field descends. -/
private theorem finite_separable_field_points_full (F Fs A B : Type*)
    [Field F] [Field Fs] [Algebra F Fs] [IsSepClosure F Fs]
    [CommRing A] [Algebra F A] [Field B] [Algebra F B]
    [Algebra.IsSeparable F B]
    (h : (B →ₐ[F] Fs) → (A →ₐ[F] Fs))
    (hequiv : ∀ (g : Fs ≃ₐ[F] Fs) (ψ : B →ₐ[F] Fs),
      h ((g : Fs →ₐ[F] Fs).comp ψ) = (g : Fs →ₐ[F] Fs).comp (h ψ)) :
    ∃ f : A →ₐ[F] B, ∀ ψ : B →ₐ[F] Fs, ψ.comp f = h ψ := by
  classical
  letI : IsSepClosed Fs := IsSepClosure.sep_closed F
  let η : B →ₐ[F] Fs := IsSepClosed.lift
  let L : IntermediateField F Fs := η.fieldRange
  let e : B ≃ₐ[F] L := AlgEquiv.ofInjective η η.injective
  let θ : A →ₐ[F] Fs := h η
  have hval (a : A) : θ a ∈ L := by
    have hfixed : θ a ∈ IntermediateField.fixedField L.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      have hη : (g : Fs →ₐ[F] Fs).comp η = η := by
        ext b
        exact (IntermediateField.mem_fixingSubgroup_iff L g).mp hg
          (η b) ⟨b, rfl⟩
      have hh := hequiv g η
      rw [hη] at hh
      exact (congrArg (fun ρ : A →ₐ[F] Fs => ρ a) hh).symm
    rwa [InfiniteGalois.fixedField_fixingSubgroup L] at hfixed
  let θL : A →ₐ[F] L := θ.codRestrict L.toSubalgebra hval
  let f : A →ₐ[F] B := e.symm.toAlgHom.comp θL
  have hbase : η.comp f = θ := by
    ext a
    change η (e.symm (θL a)) = θ a
    exact congrArg Subtype.val (e.apply_symm_apply (θL a))
  refine ⟨f, fun ψ => ?_⟩
  haveI : Algebra.IsSeparable L Fs :=
    Algebra.isSeparable_tower_top_of_isSeparable F L Fs
  let j : L →ₐ[F] Fs := ψ.comp e.symm.toAlgHom
  obtain ⟨γ, hγ⟩ :=
    (IsSepClosed.surjective_restrictDomain_of_isSeparable
      (K := F) (M := Fs) (E := Fs) L) j
  let g : Fs ≃ₐ[F] Fs :=
    AlgEquiv.ofBijective γ
      (Normal.toIsAlgebraic.algHom_bijective₂ γ (AlgHom.id F Fs)).1
  have hg : (g : Fs →ₐ[F] Fs).comp η = ψ := by
    ext b
    have hb := congrArg (fun ρ : L →ₐ[F] Fs => ρ (e b)) hγ
    simpa [j, g, e] using hb
  calc
    ψ.comp f = ((g : Fs →ₐ[F] Fs).comp η).comp f := by rw [hg]
    _ = (g : Fs →ₐ[F] Fs).comp (η.comp f) := by rw [AlgHom.comp_assoc]
    _ = (g : Fs →ₐ[F] Fs).comp (h η) := by rw [hbase]
    _ = h ((g : Fs →ₐ[F] Fs).comp η) := (hequiv g η).symm
    _ = h ψ := by rw [hg]

/-- [lem:7.1.10] (Galois equivalence) Let `F` be a field, `G_F = Gal(F_s/F)`. The
functor `X ↦ X(F_s)` from finite étale `F`-schemes to finite `G_F`-sets is an equivalence of
categories, compatible with fiber products; restricting to group objects, `G ↦ G(F_s)` is an
equivalence between finite étale `F`-groups and finite `G_F`-modules.

Modeling.  We make the algebra side concrete: a finite étale `F`-scheme is `Spec A` for a
finite étale `F`-algebra `A` (carried as Mathlib's `Algebra.Etale F A`; over a field this is
equivalent to `Module.Finite F A ∧ Algebra.FormallyEtale F A`), its `F_s`-points are the `F`-algebra
homomorphisms `A →ₐ[F] F_s`, and the Galois action is post-composition by
`g : F_s ≃ₐ[F] F_s`.  The two halves of the equivalence become:

* **essential surjectivity** (the group version, applied to a finite `G_F`-module `M` whose
  action is discrete — `hdisc`: every element is fixed by the subgroup fixing some finite
  subextension): there is a finite étale `F`-algebra `A` together with a `G_F`-equivariant
  bijection `(A →ₐ[F] F_s) ≃ M`.  We realise `A` as a subalgebra of the function algebra
  `M → F_s` (the intended witness is the algebra of Galois-equivariant functions), which keeps
  the existential instance-friendly without quantifying over ring structures;
* **full faithfulness**: for finite étale `F`-algebras `A`, `B`, the contravariant map
  `f ↦ (ψ ↦ ψ ∘ f)` from `A →ₐ[F] B` to maps `(B →ₐ[F] F_s) → (A →ₐ[F] F_s)` is injective,
  and every *`G_F`-equivariant* map of points sets arises this way.

Scope: compatibility with fiber products is not encoded (it is formal from the equivalence,
as the book notes); the set-level (non-group) statement is the same assertion with the
`AddCommGroup` structures erased and is subsumed by the full-faithfulness clause, which is
stated for arbitrary finite étale algebras.  The fullness/faithfulness clause quantifies over
algebras in an auxiliary universe (`Type*`), which is harmless for the intended instance. -/
theorem lem_7_1_10 (F Fs : Type*) [Field F] [Field Fs] [Algebra F Fs] [IsSepClosure F Fs]
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction (Fs ≃ₐ[F] Fs) M]
    -- discreteness of the Galois action: each element is fixed by an open subgroup
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
        ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m) :
    -- essential surjectivity: a finite étale `F`-algebra with equivariant points `≃ M`
    -- (`Algebra.Etale F ↥A` ⇔ `Module.Finite F A ∧ Algebra.FormallyEtale F A` over a field)
    (∃ A : Subalgebra F (M → Fs), Algebra.Etale F A ∧
      Nonempty { e : (A →ₐ[F] Fs) ≃ M // ∀ (g : Fs ≃ₐ[F] Fs) (φ : A →ₐ[F] Fs),
        e ((g : Fs →ₐ[F] Fs).comp φ) = g • e φ }) ∧
    -- full faithfulness of `A ↦ (A →ₐ[F] F_s)` on finite étale `F`-algebras
    (∀ (A B : Type*) [CommRing A] [CommRing B] [Algebra F A] [Algebra F B],
      ∀ [Algebra.Etale F A] [Algebra.Etale F B],
      -- faithfulness: a map of algebras is determined by its action on `F_s`-points
      (∀ f₁ f₂ : A →ₐ[F] B, (∀ ψ : B →ₐ[F] Fs, ψ.comp f₁ = ψ.comp f₂) → f₁ = f₂) ∧
      -- fullness: every equivariant map of `F_s`-points comes from a map of algebras
      (∀ h : (B →ₐ[F] Fs) → (A →ₐ[F] Fs),
        (∀ (g : Fs ≃ₐ[F] Fs) (ψ : B →ₐ[F] Fs),
          h ((g : Fs →ₐ[F] Fs).comp ψ) = (g : Fs →ₐ[F] Fs).comp (h ψ)) →
        ∃ f : A →ₐ[F] B, ∀ ψ : B →ₐ[F] Fs, ψ.comp f = h ψ)) := by
  classical
  constructor
  · let A := equivariantFunctionAlgebra F Fs M
    have hbij : Function.Bijective (equivariantFunctionEval F Fs M) :=
      ⟨equivariantFunctionEval_injective F Fs M hdisc,
        equivariantFunctionEval_surjective F Fs M⟩
    let e : M ≃ (A →ₐ[F] Fs) := Equiv.ofBijective
      (equivariantFunctionEval F Fs M) hbij
    refine ⟨A, equivariantFunction_etale F Fs M hdisc, ⟨e.symm, ?_⟩⟩
    intro g φ
    apply e.injective
    simp only [e.apply_symm_apply]
    simpa only [show equivariantFunctionEval F Fs M (e.symm φ) = φ from
      e.apply_symm_apply φ] using
      (equivariantFunctionEval_equivariant F Fs M g (e.symm φ)).symm
  · intro A B _ _ _ _ _ _
    constructor
    · exact etale_points_faithful F Fs A B
    · intro h hequiv
      obtain ⟨I, hI, Bi, hfield, hAlg, e, hsep⟩ :=
        (Algebra.Etale.iff_exists_algEquiv_prod F B).mp inferInstance
      letI : Finite I := hI
      letI (i : I) : Field (Bi i) := hfield i
      letI (i : I) : Algebra F (Bi i) := hAlg i
      letI (i : I) : Algebra.IsSeparable F (Bi i) := (hsep i).2
      let ι (i : I) (ψ : Bi i →ₐ[F] Fs) : B →ₐ[F] Fs :=
        ψ.comp ((Pi.evalAlgHom F Bi i).comp e.toAlgHom)
      have hι (i : I) (g : Fs ≃ₐ[F] Fs) (ψ : Bi i →ₐ[F] Fs) :
          ι i ((g : Fs →ₐ[F] Fs).comp ψ) =
            (g : Fs →ₐ[F] Fs).comp (ι i ψ) := by
        rfl
      have hfull (i : I) : ∃ f : A →ₐ[F] Bi i,
          ∀ ψ : Bi i →ₐ[F] Fs, ψ.comp f = h (ι i ψ) := by
        apply finite_separable_field_points_full F Fs A (Bi i) (fun ψ => h (ι i ψ))
        intro g ψ
        rw [hι]
        exact hequiv g (ι i ψ)
      let fcoord (i : I) : A →ₐ[F] Bi i := (hfull i).choose
      let f : A →ₐ[F] B := e.symm.toAlgHom.comp (Pi.algHom F Bi fcoord)
      refine ⟨f, fun ψ => ?_⟩
      let δ : (∀ i, Bi i) →ₐ[F] Fs := ψ.comp e.symm.toAlgHom
      obtain ⟨i, ξ, hδ⟩ := algHom_pi_field_factor F Fs I Bi δ
      have hψ : ψ = ι i ξ := by
        ext b
        have hv := congrArg (fun ρ : (∀ i, Bi i) →ₐ[F] Fs => ρ (e b)) hδ
        simpa [δ, ι] using hv
      rw [hψ]
      have hfi := (hfull i).choose_spec ξ
      ext a
      have hleft : (ι i ξ).comp f a = ξ (fcoord i a) := by
        simp [ι, f, fcoord]
      rw [hleft]
      exact congrArg (fun ρ : A →ₐ[F] Fs => ρ a) hfi

end BrinonConrad_7_1_10

end PAdicHodge.Section07

end BrinonConrad_Lem_7_1_10

#print axioms BrinonConrad_Lem_7_1_10.PAdicHodge.Section07.lem_7_1_10
