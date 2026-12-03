/- @problem
id:          NT-0111
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.3.1.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Lem_3_1_3.lean
status:      in-review
targets:     lem_3_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/120
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_3_1_3


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

section BrinonConrad_3_1_3

private lemma semilinear_map_zero {V : Type*} [AddCommGroup V] [Module E V]
    (T : SemilinearEnd E (frobE p E) V) : T.toFun 0 = 0 := by
  have h := T.map_add' 0 0
  have h' := congrArg (fun z : V => z - T.toFun 0) h
  simpa only [add_zero, sub_self, add_sub_cancel_left] using h'.symm

private def semilinear_addHom {V : Type*} [AddCommGroup V] [Module E V]
    (T : SemilinearEnd E (frobE p E) V) : V →+ V where
  toFun := T.toFun
  map_zero' := semilinear_map_zero p E T
  map_add' := T.map_add'

private lemma semilinear_span_basis {V : Type*} [AddCommGroup V] [Module E V]
    [Module.Finite E V] (T : SemilinearEnd E (frobE p E) V)
    (hT : IsEtaleSemilinear E (frobE p E) V T)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι E V) :
    Submodule.span E (Set.range (fun i => T.toFun (b i))) = ⊤ := by
  apply top_unique
  rw [← hT.span_range]
  apply Submodule.span_le.mpr
  rintro y ⟨x, rfl⟩
  have hx : x ∈ Submodule.span E (Set.range b) := by
    rw [b.span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp [semilinear_map_zero]
  | add x y _ _ hx hy =>
      rw [T.map_add']
      exact add_mem hx hy
  | smul c x _ hx =>
      rw [T.map_smul']
      exact Submodule.smul_mem _ _ hx

private lemma semilinear_basis_image_independent {V : Type*} [AddCommGroup V]
    [Module E V] [Module.Finite E V]
    (T : SemilinearEnd E (frobE p E) V)
    (hT : IsEtaleSemilinear E (frobE p E) V T)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι E V) :
    LinearIndependent E (fun i => T.toFun (b i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [semilinear_span_basis p E T hT b]
  · simpa using (Module.finrank_eq_nat_card_basis b).symm

private lemma semilinear_image_independent {V : Type*} [AddCommGroup V]
    [Module E V] [Module.Finite E V]
    (T : SemilinearEnd E (frobE p E) V)
    (hT : IsEtaleSemilinear E (frobE p E) V T)
    {ι : Type*} [Fintype ι] {v : ι → V} (hv : LinearIndependent E v) :
    LinearIndependent E (fun i => T.toFun (v i)) := by
  classical
  let b := Module.Basis.extend hv.linearIndepOn_id
  letI : Fintype (hv.linearIndepOn_id.extend (Set.subset_univ _)) :=
    FiniteDimensional.fintypeBasisIndex b
  let f : ι → hv.linearIndepOn_id.extend (Set.subset_univ _) := fun i =>
    ⟨v i, hv.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hv.injective
    exact congrArg Subtype.val hij
  have hb : ∀ i, b (f i) = v i := by
    intro i
    simp [b, f]
  have hbi := semilinear_basis_image_independent p E T hT b
  convert hbi.comp f hf using 1
  ext i
  exact congrArg T.toFun (hb i).symm

private noncomputable def semilinear_restrict {V : Type*} [AddCommGroup V] [Module E V]
    (T : SemilinearEnd E (frobE p E) V) (S : Submodule E V)
    (hS : ∀ x : S, T.toFun x ∈ S) : SemilinearEnd E (frobE p E) S where
  toFun x := ⟨T.toFun x, hS x⟩
  map_add' x y := Subtype.ext (T.map_add' x y)
  map_smul' c x := Subtype.ext (T.map_smul' c x)

private lemma semilinear_restrict_etale {V : Type*} [AddCommGroup V]
    [Module E V] [Module.Finite E V]
    (T : SemilinearEnd E (frobE p E) V)
    (hT : IsEtaleSemilinear E (frobE p E) V T)
    (S : Submodule E V) (hS : ∀ x : S, T.toFun x ∈ S) :
    IsEtaleSemilinear E (frobE p E) S (semilinear_restrict p E T S hS) := by
  classical
  let b := Module.Basis.ofVectorSpace E S
  letI : Fintype (Module.Basis.ofVectorSpaceIndex E S) :=
    FiniteDimensional.fintypeBasisIndex b
  have hli : LinearIndependent E (fun i => (b i : V)) :=
    b.linearIndependent.map' S.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  have hli' : LinearIndependent E
      (fun i => T.toFun (b i : V)) := semilinear_image_independent p E T hT hli
  have hliS : LinearIndependent E
      (fun i => (semilinear_restrict p E T S hS).toFun (b i)) := by
    apply LinearIndependent.of_comp S.subtype
    exact hli'
  refine ⟨?_⟩
  have hsp := hliS.span_eq_top_of_card_eq_finrank'
    (by simpa using (Module.finrank_eq_nat_card_basis b).symm)
  apply top_unique
  rw [← hsp]
  apply Submodule.span_mono
  rintro y ⟨i, rfl⟩
  exact ⟨b i, rfl⟩

private noncomputable def semilinear_quotient {V : Type*} [AddCommGroup V]
    [Module E V] (T : SemilinearEnd E (frobE p E) V)
    (S : Submodule E V) (hS : ∀ x : S, T.toFun x ∈ S) :
    SemilinearEnd E (frobE p E) (V ⧸ S) where
  toFun q := Quotient.liftOn q (fun x => Submodule.Quotient.mk (T.toFun x)) (by
    intro x y hxy
    apply (Submodule.Quotient.eq S).mpr
    have hxy' : x - y ∈ S := (S.quotientRel_def).mp hxy
    change (semilinear_addHom p E T) x - (semilinear_addHom p E T) y ∈ S
    rw [← (semilinear_addHom p E T).map_sub]
    exact hS ⟨x - y, hxy'⟩)
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
        change Submodule.Quotient.mk (T.toFun (x + y)) =
          Submodule.Quotient.mk (T.toFun x) + Submodule.Quotient.mk (T.toFun y)
        rw [T.map_add', Submodule.Quotient.mk_add]
  map_smul' c x := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
      change Submodule.Quotient.mk (T.toFun (c • x)) =
        (frobE p E) c • Submodule.Quotient.mk (T.toFun x)
      rw [T.map_smul', Submodule.Quotient.mk_smul]

private lemma semilinear_quotient_etale {V : Type*} [AddCommGroup V]
    [Module E V] (T : SemilinearEnd E (frobE p E) V)
    (hT : IsEtaleSemilinear E (frobE p E) V T)
    (S : Submodule E V) (hS : ∀ x : S, T.toFun x ∈ S) :
    IsEtaleSemilinear E (frobE p E) (V ⧸ S)
      (semilinear_quotient p E T S hS) := by
  refine ⟨?_⟩
  apply top_unique
  intro q _
  induction q using Submodule.Quotient.induction_on with | _ x =>
    have hx : x ∈ Submodule.span E (Set.range T.toFun) := by
      rw [hT.span_range]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨u, rfl⟩
        exact Submodule.subset_span ⟨Submodule.Quotient.mk u, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
        rw [Submodule.Quotient.mk_add]
        exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | smul c x _ hx =>
        rw [Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ c (hx Submodule.mem_top)

/-- [lem:3.1.3] The category `ΦM_E^ét` is abelian; concretely, if `h : M' → M` is a
morphism of étale φ-modules (an `E`-linear map intertwining the Frobenii) then
`ker h`, `im h`, and `coker h` carry *induced* Frobenius endomorphisms that are again
étale. The induced Frobenii are pinned: on `ker h` and `im h` they agree with the
restrictions of `φ_{M'}` resp. `φ_M`, and on `coker h` with the map induced by `φ_M`
on residue classes. -/
theorem lem_3_1_3
    (M' M : Type*) [AddCommGroup M'] [Module E M'] [Module.Finite E M']
    [AddCommGroup M] [Module E M] [Module.Finite E M]
    (φM' : SemilinearEnd E (frobE p E) M') (φM : SemilinearEnd E (frobE p E) M)
    (hM' : IsEtaleSemilinear E (frobE p E) M' φM')
    (hM : IsEtaleSemilinear E (frobE p E) M φM)
    (h : M' →ₗ[E] M)
    (hcomm : ∀ x, h (φM'.toFun x) = φM.toFun (h x)) :
    (∃ φker : SemilinearEnd E (frobE p E) (LinearMap.ker h),
        (∀ x : LinearMap.ker h, (φker.toFun x : M') = φM'.toFun (x : M')) ∧
        IsEtaleSemilinear E (frobE p E) (LinearMap.ker h) φker) ∧
    (∃ φim : SemilinearEnd E (frobE p E) (LinearMap.range h),
        (∀ y : LinearMap.range h, (φim.toFun y : M) = φM.toFun (y : M)) ∧
        IsEtaleSemilinear E (frobE p E) (LinearMap.range h) φim) ∧
    (∃ φcoker : SemilinearEnd E (frobE p E) (M ⧸ LinearMap.range h),
        (∀ x : M, φcoker.toFun (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (φM.toFun x)) ∧
        IsEtaleSemilinear E (frobE p E) (M ⧸ LinearMap.range h) φcoker) := by
  have hker : ∀ x : LinearMap.ker h, φM'.toFun x ∈ LinearMap.ker h := by
    intro x
    change h (φM'.toFun x) = 0
    rw [hcomm, show h (x : M') = 0 from x.property, semilinear_map_zero]
  have him : ∀ y : LinearMap.range h, φM.toFun y ∈ LinearMap.range h := by
    rintro ⟨y, x, rfl⟩
    exact ⟨φM'.toFun x, hcomm x⟩
  refine ⟨⟨semilinear_restrict p E φM' (LinearMap.ker h) hker,
    (fun x => rfl), semilinear_restrict_etale p E φM' hM' _ hker⟩,
    ⟨semilinear_restrict p E φM (LinearMap.range h) him,
    (fun y => rfl), semilinear_restrict_etale p E φM hM _ him⟩, ?_⟩
  exact ⟨semilinear_quotient p E φM (LinearMap.range h) him,
    (fun x => rfl), semilinear_quotient_etale p E φM hM _ him⟩

end BrinonConrad_3_1_3

end pTorsion

end PAdicHodge.Section03

end BrinonConrad_Lem_3_1_3
