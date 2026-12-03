/- @problem
id:          NT-0109
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.3.4.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Exer_3_4_2.lean
status:      staging
targets:     exer_3_4_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/118
upstream:
reviewed_by:
defects:
-/
import Mathlib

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

section BrinonConrad_3_4_2

/-- [exer:3.4.2] (Description of the dual Frobenius.) For an étale φ-module `M₀` over
`E`, there is a `φ_E`-semilinear endomorphism `φ_{M₀^∨}` of the `E`-linear dual,
pinned by the book's defining relation `φ_{M₀^∨}(ℓ)(φ_{M₀}(m)) = φ_E(ℓ(m))`: the
`E`-linearization of `φ_{M₀^∨}` is the composite
`φ_E^*(M₀^∨) ≃ (φ_E^*(M₀))^∨ ≃ M₀^∨`, the last map being inverse-transpose of the
linearization isomorphism of `φ_{M₀}`. Since `φ_{M₀}(M₀)` spans `M₀` (étaleness),
the relation determines `φdual` uniquely; we assert it exists and is again étale. -/
theorem exer_3_4_2 (M₀ : Type*) [AddCommGroup M₀] [Module E M₀] [Module.Finite E M₀]
    (φM : SemilinearEnd E (frobE p E) M₀) (het : IsEtaleSemilinear E (frobE p E) M₀ φM) :
    ∃ φdual : SemilinearEnd E (frobE p E) (Module.Dual E M₀),
      (∀ (ℓ : Module.Dual E M₀) (m : M₀),
        φdual.toFun ℓ (φM.toFun m) = frobE p E (ℓ m)) ∧
      IsEtaleSemilinear E (frobE p E) (Module.Dual E M₀) φdual := by
  classical
  let n := Module.finrank E M₀
  let B : Module.Basis (Fin n) E M₀ := Module.finBasis E M₀
  have hzero : φM.toFun 0 = 0 := by
    have h := φM.map_add' 0 0
    have := congrArg (fun z : M₀ => z - φM.toFun 0) h
    simpa using this.symm
  have hspan : ⊤ ≤ Submodule.span E (Set.range fun i : Fin n => φM.toFun (B i)) := by
    have hrange : Submodule.span E (Set.range φM.toFun) ≤
        Submodule.span E (Set.range fun i : Fin n => φM.toFun (B i)) := by
      apply Submodule.span_le.mpr
      rintro y ⟨x, rfl⟩
      have hsum (s : Finset (Fin n)) :
          φM.toFun (∑ i ∈ s, (B.repr x i) • B i) =
            ∑ i ∈ s, (frobE p E (B.repr x i)) • φM.toFun (B i) := by
        induction s using Finset.induction_on with
        | empty => simp [hzero]
        | @insert i s hi ih =>
            simp only [Finset.sum_insert hi, φM.map_add', φM.map_smul', ih]
      rw [← B.sum_repr x]
      rw [hsum]
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← het.span_range]
    exact hrange
  have hli : LinearIndependent E (fun i : Fin n => φM.toFun (B i)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank hspan
    simp [n]
  let C : Module.Basis (Fin n) E M₀ :=
    Module.Basis.mk hli (by simpa using hspan)
  have hdecomp (x : M₀) :
      φM.toFun x = ∑ i : Fin n, (frobE p E (B.repr x i)) • C i := by
    have hsum (s : Finset (Fin n)) :
        φM.toFun (∑ i ∈ s, (B.repr x i) • B i) =
          ∑ i ∈ s, (frobE p E (B.repr x i)) • φM.toFun (B i) := by
      induction s using Finset.induction_on with
      | empty => simp [hzero]
      | @insert i s hi ih =>
          simp only [Finset.sum_insert hi, φM.map_add', φM.map_smul', ih]
    rw [← B.sum_repr x, hsum]
    simp [C, Module.Basis.mk_apply]
  let f (ℓ : Module.Dual E M₀) : Module.Dual E M₀ :=
    C.constr E (fun i => frobE p E (ℓ (B i)))
  have hf_add (ℓ₁ ℓ₂ : Module.Dual E M₀) : f (ℓ₁ + ℓ₂) = f ℓ₁ + f ℓ₂ := by
    apply LinearMap.ext
    intro x
    simp only [f, Module.Basis.constr_apply, LinearMap.add_apply, map_add, smul_eq_mul]
    simp only [mul_add]
    rw [Finsupp.sum_add]
  have hf_smul (c : E) (ℓ : Module.Dual E M₀) :
      f (c • ℓ) = (frobE p E c) • f ℓ := by
    apply LinearMap.ext
    intro x
    simp only [f, Module.Basis.constr_apply, LinearMap.smul_apply, map_mul, smul_eq_mul]
    simp only [Finsupp.sum]
    calc
      (C.repr x).support.sum (fun i => (C.repr x) i *
          (frobE p E c * frobE p E (ℓ (B i)))) =
          (C.repr x).support.sum (fun i => frobE p E c *
            ((C.repr x) i * frobE p E (ℓ (B i)))) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = frobE p E c * (C.repr x).support.sum
          (fun i => (C.repr x) i * frobE p E (ℓ (B i))) := by
            rw [Finset.mul_sum]
  have hf_eval (ℓ : Module.Dual E M₀) (i : Fin n) :
      f ℓ (C i) = frobE p E (ℓ (B i)) := by
    simp [f]
  have hℓ_repr (ℓ : Module.Dual E M₀) (x : M₀) :
      ℓ x = ∑ i : Fin n, (B.repr x i) * ℓ (B i) := by
    calc
      ℓ x = ℓ (∑ i : Fin n, (B.repr x i) • B i) := by rw [B.sum_repr x]
      _ = ∑ i : Fin n, (B.repr x i) * ℓ (B i) := by
        rw [map_sum]
        simp [map_smul]
  have hf_relation (ℓ : Module.Dual E M₀) (x : M₀) :
      f ℓ (φM.toFun x) = frobE p E (ℓ x) := by
    rw [hdecomp]
    simp only [map_sum, map_smul]
    simp_rw [hf_eval]
    rw [hℓ_repr]
    simp [map_sum, map_mul]
  have hf_basis (i : Fin n) : f (B.dualBasis i) = C.dualBasis i := by
    apply C.ext
    intro j
    simp only [f, Module.Basis.constr_apply, Module.Basis.repr_self,
      Module.Basis.dualBasis_apply_self]
    by_cases h : j = i <;> simp [h]
  have hdualspan : ⊤ ≤ Submodule.span E (Set.range f) := by
    rw [← C.dualBasis.span_eq]
    apply Submodule.span_mono
    rintro y ⟨i, rfl⟩
    exact ⟨B.dualBasis i, hf_basis i⟩
  refine ⟨⟨f, hf_add, hf_smul⟩, hf_relation, ?_⟩
  exact ⟨le_antisymm le_top hdualspan⟩

end BrinonConrad_3_4_2

end pTorsion

end PAdicHodge.Section03
