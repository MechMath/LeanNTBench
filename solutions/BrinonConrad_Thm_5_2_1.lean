/- @problem
id:          NT-0139
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.5.2.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Thm_5_2_1.lean
status:      in-review
targets:     thm_5_2_1_i, thm_5_2_1_ii_exact, thm_5_2_1_ii_subquot, thm_5_2_1_iii_tensor, thm_5_2_1_iii_dual, thm_5_2_1_iii_extpow, thm_5_2_1_iii_sympow
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/149
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace NT0139Proof

theorem independent_fixed_vectors
    {K L M ι T : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    [Fintype ι] [DecidableEq ι]
    (v : ι → M) (hv : LinearIndependent K v)
    (actL : T → L → L) (honeL : ∀ τ, actL τ 1 = 1)
    (act : T → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (actL τ c) • act τ x)
    (hfixedL : ∀ c : L, (∀ τ, actL τ c = c) →
      ∃ k : K, algebraMap K L k = c)
    (hfix : ∀ τ i, act τ (v i) = v i) : LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → L),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → L := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        _ = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hrelTrans (τ : T) :
        (∑ k ∈ s, (actL τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : T) : ∀ k ∈ s.erase i, actL τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (actL τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (actL τ (d i) - d i) • v i = 0 := by
        rw [hdi, honeL, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (actL τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actL τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actL τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : T, actL τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using honeL τ
      · exact hdiff τ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedL (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K L (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        _ = ∑ k ∈ s, (algebraMap K L (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul L (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hv) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exact False.elim ((one_ne_zero (α := L)) (hdi ▸ hdizero))


end NT0139Proof

/-!
Generic linear-algebra helpers for NT-0139(iii).  These stay independent of the
benchmark's representation-theoretic definitions, so that the solution file can
use them for both the exterior- and symmetric-tensor arguments.
-/

namespace NT0139Powers

open scoped TensorProduct

section BaseChange

variable {K A M N : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A scalar extension from a field reflects and preserves bijectivity. -/
theorem baseChange_bijective_iff (f : M →ₗ[K] N) :
    Function.Bijective (LinearMap.baseChange A f) ↔ Function.Bijective f := by
  letI : Module.Free K A := Module.Free.of_divisionRing K A
  simpa only [LinearMap.baseChange_eq_ltensor] using
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective K A f)

end BaseChange

section BaseChangeSquare

variable {K A M N X Y : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

/-- Faithfully flat descent of a bijection through a commuting base-change square. -/
theorem bijective_of_baseChange_square (f : M →ₗ[K] N)
    (u : (A ⊗[K] M) ≃ₗ[A] X) (v : (A ⊗[K] N) ≃ₗ[A] Y)
    (g : X →ₗ[A] Y) (hg : Function.Bijective g)
    (h : v.toLinearMap ∘ₗ LinearMap.baseChange A f = g ∘ₗ u.toLinearMap) :
    Function.Bijective f := by
  have hbase : Function.Bijective (LinearMap.baseChange A f) := by
    have heq : LinearMap.baseChange A f = v.symm.toLinearMap ∘ₗ g ∘ₗ u.toLinearMap := by
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun h x
      exact v.injective (by simpa using hx)
    rw [heq]
    exact (v.symm.bijective.comp hg).comp u.bijective
  exact (baseChange_bijective_iff f).mp hbase

end BaseChangeSquare

section Exterior

variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup P] [Module K P]

/-- Linear maps out of an exterior power are determined by pure wedges. -/
theorem exterior_linearMap_ext (r : ℕ) (f g : (⋀[K]^r M) →ₗ[K] P)
    (h : ∀ v : Fin r → M,
      f (exteriorPower.ιMulti K r v) = g (exteriorPower.ιMulti K r v)) :
    f = g := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span K r M)
  rintro _ ⟨v, rfl⟩
  exact h v

/-- Exterior power preserves a linear bijection over a field. -/
theorem exterior_map_bijective (r : ℕ) (f : M →ₗ[K] N)
    (hf : Function.Bijective f) :
    Function.Bijective (exteriorPower.map r f) :=
  ⟨exteriorPower.map_injective_field hf.1,
    exteriorPower.map_surjective hf.2⟩

end Exterior

section PowerBaseChangeBasis

variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [LinearOrder I]

/-- Scalar extension commutes with exterior power, expressed using a chosen basis. -/
noncomputable def exteriorBaseChangeEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] (⋀[K]^r M) ≃ₗ[A] ⋀[A]^r (A ⊗[K] M) :=
  ((b.exteriorPower r).baseChange A).equiv
    ((b.baseChange A).exteriorPower r) (Equiv.refl _)

@[simp] theorem exteriorBaseChangeEquiv_basis (b : Module.Basis I K M) (r : ℕ)
    (s : Set.powersetCard I r) :
    exteriorBaseChangeEquiv b r (1 ⊗ₜ[K] b.exteriorPower r s) =
      (b.baseChange A).exteriorPower r s := by
  rw [← Module.Basis.baseChange_apply]
  exact Module.Basis.equiv_apply _ _ _ _

/-- Scalar extension commutes with a finite indexed tensor power, expressed using a basis. -/
noncomputable def piTensorBaseChangeEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] (⨂[K]^r M) ≃ₗ[A] (⨂[A]^r (A ⊗[K] M)) :=
  ((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A).equiv
    (Basis.piTensorProduct (fun _ : Fin r => b.baseChange A)) (Equiv.refl _)

set_option maxRecDepth 2000 in
@[simp] theorem piTensorBaseChangeEquiv_basis (b : Module.Basis I K M) (r : ℕ)
    (p : Fin r → I) :
    piTensorBaseChangeEquiv b r
        (1 ⊗ₜ[K] PiTensorProduct.tprod K (fun i => b (p i))) =
      PiTensorProduct.tprod A (fun i => 1 ⊗ₜ[K] b (p i)) := by
  rw [← Basis.piTensorProduct_apply, ← Module.Basis.baseChange_apply]
  change (((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A).equiv
    (Basis.piTensorProduct (fun _ : Fin r => b.baseChange A)) (Equiv.refl _))
      (((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A) p) = _
  rw [Module.Basis.equiv_apply, Basis.piTensorProduct_apply]
  simp

end PowerBaseChangeBasis

section PiTensorConstantCodomain

variable {K ι Q : Type*} [CommRing K]
variable {M N : ι → Type*}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
variable [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
variable [AddCommGroup Q] [Module K Q]

theorem piTensor_linearMap_ext (f g : (⨂[K] i, M i) →ₗ[K] Q)
    (h : ∀ v : ∀ i, M i,
      f (PiTensorProduct.tprod K v) = g (PiTensorProduct.tprod K v)) :
    f = g := by
  apply PiTensorProduct.ext
  exact MultilinearMap.ext h

/-- The indexed tensor product of a pointwise family of linear bijections is bijective. -/
theorem piTensor_map_bijective (e : ∀ i, M i ≃ₗ[K] N i) :
    Function.Bijective (PiTensorProduct.map (fun i => (e i).toLinearMap)) := by
  let f := PiTensorProduct.map (fun i => (e i).toLinearMap)
  let g := PiTensorProduct.map (fun i => (e i).symm.toLinearMap)
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    apply piTensor_linearMap_ext
    intro v
    simp
  have hfg : f ∘ₗ g = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    apply piTensor_linearMap_ext
    intro v
    simp
  exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun hgf x),
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun hfg x)⟩

end PiTensorConstantCodomain

section FixedSubmodule

variable {K ι M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Fixed point submodules for a family of linear operators. -/
def fixedSubmodule (a : ι → M →ₗ[K] M) : Submodule K M where
  carrier := {x | ∀ i, a i x = x}
  zero_mem' := fun i => by simp
  add_mem' := fun hx hy i => by rw [map_add, hx i, hy i]
  smul_mem' := fun c x hx i => by rw [map_smul, hx i]

/-- A linear equivalence intertwining two operator families restricts to their fixed points. -/
noncomputable def fixedSubmoduleEquiv (a : ι → M →ₗ[K] M) (b : ι → N →ₗ[K] N)
    (e : M ≃ₗ[K] N) (he : ∀ i x, e (a i x) = b i (e x)) :
    fixedSubmodule a ≃ₗ[K] fixedSubmodule b where
  toFun x := ⟨e x, fun i => by rw [← he, x.property i]⟩
  invFun y := ⟨e.symm y, fun i => by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply, y.property i]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add (x : M) y)
  map_smul' c x := Subtype.ext (e.map_smul c (x : M))

end FixedSubmodule

end NT0139Powers

namespace NT0139Powers

open scoped TensorProduct

section ExteriorNaturality

variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [LinearOrder I]

local instance exteriorKModule (r : ℕ) : Module K (⋀[A]^r (A ⊗[K] M)) :=
  Module.compHom _ (algebraMap K A)

local instance exteriorKATower (r : ℕ) : IsScalarTower K A (⋀[A]^r (A ⊗[K] M)) :=
  IsScalarTower.of_compHom K A _

private noncomputable def exteriorBaseChangeAlt (r : ℕ) :
    M [⋀^Fin r]→ₗ[K] (⋀[A]^r (A ⊗[K] M)) :=
    { toFun := fun v => exteriorPower.ιMulti A r (fun i => 1 ⊗ₜ[K] v i)
      map_update_add' := by
        intro _ v i x y
        let w := fun j => (1 : A) ⊗ₜ[K] v j
        have hadd : (1 : A) ⊗ₜ[K] (x + y) =
            (1 : A) ⊗ₜ[K] x + (1 : A) ⊗ₜ[K] y := TensorProduct.tmul_add _ _ _
        have hu (z : M) : (fun j => (1 : A) ⊗ₜ[K] Function.update v i z j) =
            Function.update w i ((1 : A) ⊗ₜ[K] z) := by
          funext j
          by_cases h : j = i <;> simp [Function.update, h, w]
        rw [hu, hu, hu, hadd]
        exact (exteriorPower.ιMulti A r).map_update_add w i _ _
      map_update_smul' := by
        intro _ v i c x
        let w := fun j => (1 : A) ⊗ₜ[K] v j
        have hu (z : M) : (fun j => (1 : A) ⊗ₜ[K] Function.update v i z j) =
            Function.update w i ((1 : A) ⊗ₜ[K] z) := by
          funext j
          by_cases h : j = i <;> simp [Function.update, h, w]
        rw [hu, hu]
        have hs : (1 : A) ⊗ₜ[K] (c • x) =
            algebraMap K A c • ((1 : A) ⊗ₜ[K] x) := by simp
        rw [hs, (exteriorPower.ιMulti A r).map_update_smul]
        rfl
      map_eq_zero_of_eq' := by
        intro v i j h hij
        apply (exteriorPower.ιMulti A r).map_eq_zero_of_eq
        · simpa using congrArg (fun x => (1 : A) ⊗ₜ[K] x) h
        · exact hij }

noncomputable def exteriorBaseChangeCanonical (r : ℕ) :
    A ⊗[K] (⋀[K]^r M) →ₗ[A] ⋀[A]^r (A ⊗[K] M) :=
  LinearMap.liftBaseChange A
    (exteriorPower.alternatingMapLinearEquiv
      (exteriorBaseChangeAlt (K := K) (A := A) (M := M) r))

@[simp] theorem exteriorBaseChangeCanonical_tmul (r : ℕ) (v : Fin r → M) :
    exteriorBaseChangeCanonical (K := K) (A := A) (M := M) r
        (1 ⊗ₜ[K] exteriorPower.ιMulti K r v) =
      exteriorPower.ιMulti A r (fun j => 1 ⊗ₜ[K] v j) := by
  simp [exteriorBaseChangeCanonical, exteriorBaseChangeAlt]

private theorem exteriorBaseChangeEquiv_eq_canonical (b : Module.Basis I K M) (r : ℕ) :
    (exteriorBaseChangeEquiv b r).toLinearMap =
      exteriorBaseChangeCanonical (K := K) (A := A) (M := M) r := by
  apply ((b.exteriorPower r).baseChange A).ext
  intro s
  rw [Module.Basis.baseChange_apply]
  change exteriorBaseChangeEquiv b r (1 ⊗ₜ[K] b.exteriorPower r s) = _
  rw [exteriorBaseChangeEquiv_basis]
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [exteriorBaseChangeCanonical_tmul]
  congr 1
  funext j
  simp [Function.comp_def, Module.Basis.baseChange_apply]

@[simp] theorem exteriorBaseChangeEquiv_ιMulti (b : Module.Basis I K M)
    (r : ℕ) (v : Fin r → M) :
    exteriorBaseChangeEquiv b r
        (1 ⊗ₜ[K] exteriorPower.ιMulti K r v) =
      exteriorPower.ιMulti A r (fun j => 1 ⊗ₜ[K] v j) := by
  change (exteriorBaseChangeEquiv b r).toLinearMap
    (1 ⊗ₜ[K] exteriorPower.ιMulti K r v) = _
  rw [exteriorBaseChangeEquiv_eq_canonical b r]
  exact exteriorBaseChangeCanonical_tmul r v

end ExteriorNaturality

end NT0139Powers

namespace NT0139Powers
open scoped TensorProduct
variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [LinearOrder I]

theorem exteriorBaseChangeEquiv_inverse_ιMulti (b : Module.Basis I K M)
    (r : ℕ) (x : Fin r → (A ⊗[K] M)) :
    LinearMap.baseChange A (⋀[K]^r M).subtype
      ((exteriorBaseChangeEquiv b r).symm (exteriorPower.ιMulti A r x)) =
      (List.ofFn fun j =>
        LinearMap.baseChange A (ExteriorAlgebra.ι K : M →ₗ[K] ExteriorAlgebra K M)
          (x j)).prod := by
  let q : (⋀[A]^r (A ⊗[K] M)) →ₗ[A] (A ⊗[K] ExteriorAlgebra K M) :=
    LinearMap.baseChange A (⋀[K]^r M).subtype ∘ₗ
      (exteriorBaseChangeEquiv b r).symm.toLinearMap
  let qa : (A ⊗[K] M) [⋀^Fin r]→ₗ[A] (A ⊗[K] ExteriorAlgebra K M) :=
    (exteriorPower.alternatingMapLinearEquiv).symm q
  let p : MultilinearMap A (fun _ : Fin r => A ⊗[K] M)
      (A ⊗[K] ExteriorAlgebra K M) :=
    (MultilinearMap.mkPiAlgebraFin A r (A ⊗[K] ExteriorAlgebra K M)).compLinearMap
      (fun _ => LinearMap.baseChange A (ExteriorAlgebra.ι K : M →ₗ[K] ExteriorAlgebra K M))
  have hpq : qa.toMultilinearMap = p := by
    apply Module.Basis.ext_multilinear (fun _ : Fin r => b.baseChange A)
    intro v
    simp only [qa, exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply, q, LinearMap.comp_apply]
    have he := exteriorBaseChangeEquiv_ιMulti (A := A) b r (fun i => b (v i))
    have hes : (exteriorBaseChangeEquiv b r).symm
        (exteriorPower.ιMulti A r (fun i => 1 ⊗ₜ[K] b (v i))) =
        1 ⊗ₜ[K] exteriorPower.ιMulti K r (fun i => b (v i)) := by
      exact (exteriorBaseChangeEquiv b r).injective (by simpa using he.symm)
    change q (exteriorPower.ιMulti A r (fun i => (b.baseChange A) (v i))) =
      p (fun i => (b.baseChange A) (v i))
    simp only [Module.Basis.baseChange_apply]
    change LinearMap.baseChange A (⋀[K]^r M).subtype
      ((exteriorBaseChangeEquiv b r).symm
        (exteriorPower.ιMulti A r (fun i => 1 ⊗ₜ[K] b (v i)))) = _
    rw [hes]
    rw [LinearMap.baseChange_tmul]
    change (Algebra.TensorProduct.includeRight : ExteriorAlgebra K M →ₐ[K]
      A ⊗[K] ExteriorAlgebra K M) ((List.ofFn fun i =>
        ExteriorAlgebra.ι K (b (v i))).prod) = _
    rw [map_list_prod]
    congr 1
    simp [p, Function.comp_def]
  exact congrArg (fun z => z x) hpq
end NT0139Powers

/-!
Generic linear-algebra helpers for NT-0139(iii).  These stay independent of the
benchmark's representation-theoretic definitions, so that the solution file can
use them for both the exterior- and symmetric-tensor arguments.
-/

namespace NT0139PowersGeneral

open scoped TensorProduct

section BaseChange

variable {K A M N : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A scalar extension from a field reflects and preserves bijectivity. -/
theorem baseChange_bijective_iff (f : M →ₗ[K] N) :
    Function.Bijective (LinearMap.baseChange A f) ↔ Function.Bijective f := by
  letI : Module.Free K A := Module.Free.of_divisionRing K A
  simpa only [LinearMap.baseChange_eq_ltensor] using
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective K A f)

end BaseChange

section BaseChangeSquare

variable {K A M N X Y : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

/-- Faithfully flat descent of a bijection through a commuting base-change square. -/
theorem bijective_of_baseChange_square (f : M →ₗ[K] N)
    (u : (A ⊗[K] M) ≃ₗ[A] X) (v : (A ⊗[K] N) ≃ₗ[A] Y)
    (g : X →ₗ[A] Y) (hg : Function.Bijective g)
    (h : v.toLinearMap ∘ₗ LinearMap.baseChange A f = g ∘ₗ u.toLinearMap) :
    Function.Bijective f := by
  have hbase : Function.Bijective (LinearMap.baseChange A f) := by
    have heq : LinearMap.baseChange A f = v.symm.toLinearMap ∘ₗ g ∘ₗ u.toLinearMap := by
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun h x
      exact v.injective (by simpa using hx)
    rw [heq]
    exact (v.symm.bijective.comp hg).comp u.bijective
  exact (baseChange_bijective_iff f).mp hbase

end BaseChangeSquare

section Exterior

variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup P] [Module K P]

/-- Linear maps out of an exterior power are determined by pure wedges. -/
theorem exterior_linearMap_ext (r : ℕ) (f g : (⋀[K]^r M) →ₗ[K] P)
    (h : ∀ v : Fin r → M,
      f (exteriorPower.ιMulti K r v) = g (exteriorPower.ιMulti K r v)) :
    f = g := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span K r M)
  rintro _ ⟨v, rfl⟩
  exact h v

/-- Exterior power preserves a linear bijection over a field. -/
theorem exterior_map_bijective (r : ℕ) (f : M →ₗ[K] N)
    (hf : Function.Bijective f) :
    Function.Bijective (exteriorPower.map r f) :=
  ⟨exteriorPower.map_injective_field hf.1,
    exteriorPower.map_surjective hf.2⟩

end Exterior

section PowerBaseChangeBasis

variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [LinearOrder I]

/-- Scalar extension commutes with exterior power, expressed using a chosen basis. -/
noncomputable def exteriorBaseChangeEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] (⋀[K]^r M) ≃ₗ[A] ⋀[A]^r (A ⊗[K] M) :=
  ((b.exteriorPower r).baseChange A).equiv
    ((b.baseChange A).exteriorPower r) (Equiv.refl _)

@[simp] theorem exteriorBaseChangeEquiv_basis (b : Module.Basis I K M) (r : ℕ)
    (s : Set.powersetCard I r) :
    exteriorBaseChangeEquiv b r (1 ⊗ₜ[K] b.exteriorPower r s) =
      (b.baseChange A).exteriorPower r s := by
  rw [← Module.Basis.baseChange_apply]
  exact Module.Basis.equiv_apply _ _ _ _

/-- Scalar extension commutes with a finite indexed tensor power, expressed using a basis. -/
noncomputable def piTensorBaseChangeEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] (⨂[K]^r M) ≃ₗ[A] (⨂[A]^r (A ⊗[K] M)) :=
  ((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A).equiv
    (Basis.piTensorProduct (fun _ : Fin r => b.baseChange A)) (Equiv.refl _)

set_option maxRecDepth 2000 in
@[simp] theorem piTensorBaseChangeEquiv_basis (b : Module.Basis I K M) (r : ℕ)
    (p : Fin r → I) :
    piTensorBaseChangeEquiv b r
        (1 ⊗ₜ[K] PiTensorProduct.tprod K (fun i => b (p i))) =
      PiTensorProduct.tprod A (fun i => 1 ⊗ₜ[K] b (p i)) := by
  rw [← Basis.piTensorProduct_apply, ← Module.Basis.baseChange_apply]
  change (((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A).equiv
    (Basis.piTensorProduct (fun _ : Fin r => b.baseChange A)) (Equiv.refl _))
      (((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A) p) = _
  rw [Module.Basis.equiv_apply, Basis.piTensorProduct_apply]
  simp

end PowerBaseChangeBasis

section PiTensorConstantCodomain

variable {K ι Q : Type*} [CommRing K]
variable {M N : ι → Type*}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
variable [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
variable [AddCommGroup Q] [Module K Q]

theorem piTensor_linearMap_ext (f g : (⨂[K] i, M i) →ₗ[K] Q)
    (h : ∀ v : ∀ i, M i,
      f (PiTensorProduct.tprod K v) = g (PiTensorProduct.tprod K v)) :
    f = g := by
  apply PiTensorProduct.ext
  exact MultilinearMap.ext h

/-- The indexed tensor product of a pointwise family of linear bijections is bijective. -/
theorem piTensor_map_bijective (e : ∀ i, M i ≃ₗ[K] N i) :
    Function.Bijective (PiTensorProduct.map (fun i => (e i).toLinearMap)) := by
  let f := PiTensorProduct.map (fun i => (e i).toLinearMap)
  let g := PiTensorProduct.map (fun i => (e i).symm.toLinearMap)
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    apply piTensor_linearMap_ext
    intro v
    simp
  have hfg : f ∘ₗ g = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    apply piTensor_linearMap_ext
    intro v
    simp
  exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun hgf x),
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun hfg x)⟩

end PiTensorConstantCodomain

section FixedSubmodule

variable {K ι M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Fixed point submodules for a family of linear operators. -/
def fixedSubmodule (a : ι → M →ₗ[K] M) : Submodule K M where
  carrier := {x | ∀ i, a i x = x}
  zero_mem' := fun i => by simp
  add_mem' := fun hx hy i => by rw [map_add, hx i, hy i]
  smul_mem' := fun c x hx i => by rw [map_smul, hx i]

/-- A linear equivalence intertwining two operator families restricts to their fixed points. -/
noncomputable def fixedSubmoduleEquiv (a : ι → M →ₗ[K] M) (b : ι → N →ₗ[K] N)
    (e : M ≃ₗ[K] N) (he : ∀ i x, e (a i x) = b i (e x)) :
    fixedSubmodule a ≃ₗ[K] fixedSubmodule b where
  toFun x := ⟨e x, fun i => by rw [← he, x.property i]⟩
  invFun y := ⟨e.symm y, fun i => by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply, y.property i]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add (x : M) y)
  map_smul' c x := Subtype.ext (e.map_smul c (x : M))

end FixedSubmodule

end NT0139PowersGeneral

namespace NT0139PowersGeneral
open scoped TensorProduct

section SymmetricBaseChange

variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [LinearOrder I]

noncomputable def symDefect (R : Type*) [CommRing R]
    (X : Type*) [AddCommGroup X] [Module R X] (r : ℕ) :
    (⨂[R]^r X) →ₗ[R] (Equiv.Perm (Fin r) → (⨂[R]^r X)) :=
  LinearMap.pi fun σ => (PiTensorProduct.reindex R (fun _ => X) σ).toLinearMap - LinearMap.id

@[simp] theorem symDefect_apply (R : Type*) [CommRing R]
    (X : Type*) [AddCommGroup X] [Module R X] (r : ℕ)
    (x : ⨂[R]^r X) (σ : Equiv.Perm (Fin r)) :
    symDefect R X r x σ = PiTensorProduct.reindex R (fun _ => X) σ x - x := rfl

private theorem symDefect_ker_eq (R : Type*) [CommRing R]
    (X : Type*) [AddCommGroup X] [Module R X] (r : ℕ) :
    LinearMap.ker (symDefect R X r) =
      { carrier := {x | ∀ σ : Equiv.Perm (Fin r),
          PiTensorProduct.reindex R (fun _ => X) σ x = x}
        zero_mem' := by intro; simp
        add_mem' := by intro x y hx hy σ; rw [map_add, hx σ, hy σ]
        smul_mem' := by intro c x hx σ; rw [map_smul, hx σ] } := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_mk]
  constructor
  · intro hx σ
    have := congrFun hx σ
    exact sub_eq_zero.mp (by simpa [symDefect_apply] using this)
  · intro hx
    funext σ
    simp [symDefect_apply, hx σ]

private noncomputable def piTensorBaseChangeMulti (r : ℕ) :
    MultilinearMap K (fun _ : Fin r => M) (⨂[A]^r (A ⊗[K] M)) :=
  (PiTensorProduct.tprod A).restrictScalars K |>.compLinearMap
    (fun _ => (TensorProduct.mk K A M) 1)

private noncomputable def piTensorBaseChangeCanonical (r : ℕ) :
    A ⊗[K] (⨂[K]^r M) →ₗ[A] (⨂[A]^r (A ⊗[K] M)) :=
  LinearMap.liftBaseChange A (PiTensorProduct.lift (piTensorBaseChangeMulti (K := K) (A := A) (M := M) r))

@[simp] private theorem piTensorBaseChangeCanonical_tmul (r : ℕ) (v : Fin r → M) :
    piTensorBaseChangeCanonical (K := K) (A := A) (M := M) r
      (1 ⊗ₜ[K] PiTensorProduct.tprod K v) =
        PiTensorProduct.tprod A (fun i => 1 ⊗ₜ[K] v i) := by
  simp [piTensorBaseChangeCanonical, piTensorBaseChangeMulti]

private theorem piTensorBaseChangeEquiv_eq_canonical (b : Module.Basis I K M) (r : ℕ) :
    (piTensorBaseChangeEquiv b r).toLinearMap =
      piTensorBaseChangeCanonical (K := K) (A := A) (M := M) r := by
  apply ((Basis.piTensorProduct (fun _ : Fin r => b)).baseChange A).ext
  intro p
  rw [Module.Basis.baseChange_apply, Basis.piTensorProduct_apply]
  change piTensorBaseChangeEquiv b r (1 ⊗ₜ[K] PiTensorProduct.tprod K (fun i => b (p i))) = _
  rw [piTensorBaseChangeEquiv_basis, piTensorBaseChangeCanonical_tmul]

@[simp] theorem piTensorBaseChangeEquiv_tprod (b : Module.Basis I K M) (r : ℕ)
    (v : Fin r → M) :
    piTensorBaseChangeEquiv b r (1 ⊗ₜ[K] PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod A (fun i => 1 ⊗ₜ[K] v i) := by
  change (piTensorBaseChangeEquiv b r).toLinearMap _ = _
  rw [piTensorBaseChangeEquiv_eq_canonical, piTensorBaseChangeCanonical_tmul]

private theorem piTensorBaseChangeEquiv_reindex (b : Module.Basis I K M) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) (x : A ⊗[K] (⨂[K]^r M)) :
    piTensorBaseChangeEquiv b r
        (LinearMap.baseChange A
          (PiTensorProduct.reindex K (fun _ => M) σ).toLinearMap x) =
      PiTensorProduct.reindex A (fun _ => A ⊗[K] M) σ
        (piTensorBaseChangeEquiv b r x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      induction x using PiTensorProduct.induction_on with
      | smul_tprod c v =>
          rw [LinearMap.baseChange_eq_ltensor]
          simp only [PiTensorProduct.reindex_tprod, TensorProduct.tmul_smul,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe, map_smul]
          have hcoeff (a' : A) (w : Fin r → M) :
              piTensorBaseChangeEquiv b r
                (a' ⊗ₜ[K] PiTensorProduct.tprod K w) =
              a' • PiTensorProduct.tprod A (fun i => 1 ⊗ₜ[K] w i) := by
            calc
              _ = piTensorBaseChangeEquiv b r
                    (a' • ((1 : A) ⊗ₜ[K] PiTensorProduct.tprod K w)) := by
                      congr 1
                      rw [TensorProduct.smul_tmul']
                      simp
              _ = a' • piTensorBaseChangeEquiv b r
                    ((1 : A) ⊗ₜ[K] PiTensorProduct.tprod K w) :=
                      (piTensorBaseChangeEquiv b r).map_smul a' _
              _ = _ := by rw [piTensorBaseChangeEquiv_tprod]
          calc
            _ = (c • a) • PiTensorProduct.tprod A
                  (fun i => 1 ⊗ₜ[K] v (σ.symm i)) :=
                hcoeff (c • a) (fun i => v (σ.symm i))
            _ = PiTensorProduct.reindex A (fun _ => A ⊗[K] M) σ
                  ((c • a) • PiTensorProduct.tprod A
                    (fun i => 1 ⊗ₜ[K] v i)) := by
                rw [map_smul, PiTensorProduct.reindex_tprod]
            _ = _ := by
              apply congrArg (PiTensorProduct.reindex A (fun _ => A ⊗[K] M) σ)
              exact (hcoeff (c • a) v).symm
      | add x y hx hy =>
          simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (.+.) hx hy
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (.+.) hx hy

private noncomputable def symDefectCodomainEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] (Equiv.Perm (Fin r) → (⨂[K]^r M)) ≃ₗ[A]
      (Equiv.Perm (Fin r) → (⨂[A]^r (A ⊗[K] M))) :=
  (TensorProduct.piRight K A A (fun _ : Equiv.Perm (Fin r) => (⨂[K]^r M))).trans
    (LinearEquiv.piCongrRight fun _ => piTensorBaseChangeEquiv b r)

private theorem symDefect_square (b : Module.Basis I K M) (r : ℕ)
    (x : A ⊗[K] (⨂[K]^r M)) :
    symDefectCodomainEquiv b r
        (LinearMap.baseChange A (symDefect K M r) x) =
      symDefect A (A ⊗[K] M) r (piTensorBaseChangeEquiv b r x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      ext σ
      simp only [LinearMap.baseChange_tmul, symDefect_apply,
        symDefectCodomainEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
      rw [TensorProduct.tmul_sub, map_sub]
      have hre := piTensorBaseChangeEquiv_reindex b r σ (a ⊗ₜ[K] x)
      simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe] at hre
      rw [hre]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def kernelBaseChangeEquiv
    {X Z Y W : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    [AddCommGroup Y] [Module A Y] [AddCommGroup W] [Module A W]
    (d : X →ₗ[K] Z) (q : Y →ₗ[A] W)
    (eX : A ⊗[K] X ≃ₗ[A] Y) (eZ : A ⊗[K] Z ≃ₗ[A] W)
    (hsq : ∀ x, eZ (LinearMap.baseChange A d x) = q (eX x)) :
    A ⊗[K] LinearMap.ker d ≃ₗ[A] LinearMap.ker q := by
  let k := LinearMap.tensorKerEquiv A A d
  let f : A ⊗[K] LinearMap.ker d →ₗ[A] LinearMap.ker q :=
    { toFun := fun x => ⟨eX (k x), by
        change q (eX (k x : A ⊗[K] X)) = 0
        rw [← hsq]
        simpa only [LinearMap.baseChange_eq_ltensor, map_zero] using congrArg eZ (k x).property⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro a x; ext; simp }
  refine LinearEquiv.ofBijective f ?_
  constructor
  · intro x y hxy
    apply k.injective
    apply Subtype.ext
    apply eX.injective
    exact congrArg Subtype.val hxy
  · intro y
    let z : LinearMap.ker (LinearMap.baseChange A d) :=
      ⟨eX.symm y, by
        apply eZ.injective
        rw [hsq]
        simp⟩
    refine ⟨k.symm z, ?_⟩
    apply Subtype.ext
    simp [f, z, k]

noncomputable def symFixedBaseChangeEquiv (b : Module.Basis I K M) (r : ℕ) :
    A ⊗[K] LinearMap.ker (symDefect K M r) ≃ₗ[A]
      LinearMap.ker (symDefect A (A ⊗[K] M) r) :=
  kernelBaseChangeEquiv (symDefect K M r) (symDefect A (A ⊗[K] M) r)
    (piTensorBaseChangeEquiv b r) (symDefectCodomainEquiv b r)
    (symDefect_square b r)

end SymmetricBaseChange
end NT0139PowersGeneral

namespace BrinonConrad_Thm_5_2_1


namespace PAdicHodge.Section05

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct

/-! ### The diagonal action -/

/-- [§5.1, p.67] The diagonal `G`-action on `B ⊗_F V`, `g • (b ⊗ v) = (g • b) ⊗ (g • v)`,
packaged as data.  Each `act g` is an `F`-linear automorphism of `B ⊗_F V`; it is **not**
`B`-linear (it is `g`-semilinear over `B`: see `DiagAction.act_smul`).  The field
`act_tmul` pins `act` on pure tensors, hence everywhere by `F`-linearity, so `act` is the
genuine diagonal action of the book; `act_one`/`act_mul` record that it is a (left) group
action.  Such data exists precisely when `G` acts on `B` by `F`-algebra automorphisms. -/
structure DiagAction (F : Type*) [Field F] (G : Type*) [Group G]
    (B : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B]
    (V : Type*) [AddCommGroup V] [Module F V] [DistribMulAction G V] where
  act : G → (B ⊗[F] V) ≃ₗ[F] (B ⊗[F] V)
  act_tmul : ∀ (g : G) (b : B) (v : V), act g (b ⊗ₜ[F] v) = (g • b) ⊗ₜ[F] (g • v)
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ (g h : G) (x : B ⊗[F] V), act (g * h) x = act g (act h x)

/-! ### The functor `D_B` and the comparison map `α_V` -/

section Functor

variable {F : Type*} [Field F]
variable {G : Type*} [Group G]
variable {B : Type*} [CommRing B] [Algebra F B] [MulSemiringAction G B]
variable (E : Type*) [Field E] [Algebra E B]
variable {V : Type*} [AddCommGroup V] [Module F V] [DistribMulAction G V]

/-- The diagonal action is `g`-semilinear over `B`: `act g (b • x) = (g • b) • act g x`.
This is the (provable) sanity check that `DiagAction` carries the book's semilinear
action rather than a `B`-linear one. -/
theorem DiagAction.act_smul (A : DiagAction F G B V) (g : G) (b : B) (x : B ⊗[F] V) :
    A.act g (b • x) = (g • b) • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b' v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, A.act_tmul, A.act_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_mul']
  | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- [§5.1 (p.67), display before Rem. 5.2.2] `D_B(V) = (B ⊗_F V)^G`: the `G`-invariants
of the diagonal action `A`, as an `E`-submodule of `B ⊗_F V` (`E` acts on the left tensor
factor through `algebraMap E B`).  The hypothesis `hE` — the image of `E` in `B` is
`G`-invariant, i.e. `E ⊆ B^G` — is exactly what makes the invariants stable under the
`E`-scalar action. -/
def D_B (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e) :
    Submodule E (B ⊗[F] V) where
  carrier := {x | ∀ g : G, A.act g x = x}
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by
    intro e x hx g
    have h1 : (e • x : B ⊗[F] V) = (algebraMap E B e) • x := (algebraMap_smul B e x).symm
    rw [h1, A.act_smul, hE g e, hx g]

@[simp] theorem mem_D_B_iff (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (x : B ⊗[F] V) : x ∈ D_B E A hE ↔ ∀ g : G, A.act g x = x := Iff.rfl

/-- [§5.1, display (p.67)] The canonical comparison map
`α_V : B ⊗_E D_B(V) → B ⊗_F V`, `b ⊗ d ↦ b • d`: the `B`-linear base change of the
`E`-linear inclusion `D_B(V) ⊆ B ⊗_F V`.  It is the specific map of the book (pinned on
pure tensors by `alphaV_tmul`), not an arbitrary inhabitant of the Hom-space. -/
noncomputable def alphaV (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e) :
    (B ⊗[E] (D_B E A hE)) →ₗ[B] (B ⊗[F] V) :=
  ((D_B E A hE).subtype).liftBaseChange B

@[simp] theorem alphaV_tmul (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (b : B) (d : D_B E A hE) :
    alphaV E A hE (b ⊗ₜ[E] d) = b • (d : B ⊗[F] V) := rfl

/-- The base change to `B` of the canonical `F`-bilinear evaluation pairing
`V ⊗_F V^∨ → F`, landing in `B`: `B ⊗_F (V ⊗_F V^∨) → B`. -/
noncomputable def evB :
    (B ⊗[F] (V ⊗[F] (Module.Dual F V))) →ₗ[B] B :=
  (Algebra.TensorProduct.rid F B B).toLinearMap ∘ₗ
    LinearMap.baseChange B (contractRight F V)

/-- The canonical `B`-bilinear contraction `(B ⊗_F V) × (B ⊗_F V^∨) → B`, i.e. the base
change to `B` of the evaluation pairing `V × V^∨ → F`.  This is the pairing that, on
`G`-invariants, induces the perfect duality of Theorem 5.2.1(3). -/
noncomputable def pairB :
    (B ⊗[F] V) →ₗ[B] (B ⊗[F] (Module.Dual F V)) →ₗ[B] B :=
  TensorProduct.curry
    (evB ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange F B V
        (Module.Dual F V)).symm.toLinearMap)

end Functor

/-! ### Symmetric tensors (model for symmetric powers) -/

/-- The submodule of symmetric tensors in the `r`-fold tensor power `⨂[R]^r M`: those
fixed by every permutation of the factors.  This is our model for the symmetric power
`Sym^r M` in Theorem 5.2.1(3) (Mathlib has no quotient symmetric power; in characteristic
zero — the case of every application in the book — the symmetric tensors map isomorphically
onto `Sym^r M`).  Documented scoping fallback. -/
def symTensors (R : Type*) [Field R] (M : Type*) [AddCommGroup M] [Module R M] (r : ℕ) :
    Submodule R (⨂[R]^r M) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin r), PiTensorProduct.reindex R (fun _ => M) σ x = x}
  add_mem' := by intro a b ha hb σ; rw [map_add, ha σ, hb σ]
  zero_mem' := by intro σ; simp
  smul_mem' := by intro c x hx σ; rw [map_smul, hx σ]

/-! ### `(F,G)`-regularity -/

/-- [Def 5.1.1, §5.1] `B` is an `(F,G)`-regular domain, with invariant field `E` and
fraction field `C = Frac(B)`.  Fields:

* `smul_algebraMap_F`: `G` acts on `B` by `F`-algebra automorphisms (standing hypothesis
  of §5.1: "`B` an `F`-algebra domain equipped with a `G`-action as an `F`-algebra");
* `invariant_mem_range`: `B^G` is contained in the image of `E` — together with the
  hypothesis `hE` carried by the theorems (the image of `E` is `G`-invariant) this says
  exactly `E = B^G`;
* `smul_algebraMap_frac`: the `G`-action on `C` is the canonical extension of the action
  on `B` (pinned through `algebraMap B C`; `C` is a fraction field of `B` via
  `IsFractionRing B C`, so this pins the action everywhere);
* `frac_invariant_descends`: `C^G = B^G (= E)`, stated as: every `G`-invariant `x ∈ C`
  comes from `E`;
* `isUnit_of_stable_line`: every nonzero `b ∈ B` whose `F`-line `F·b` is `G`-stable is a
  unit in `B`. -/
structure FGRegular (F : Type*) [Field F] (G : Type*) [Group G]
    (B : Type*) [CommRing B] [IsDomain B] [Algebra F B] [MulSemiringAction G B]
    (E : Type*) [Field E] [Algebra E B]
    (C : Type*) [Field C] [Algebra B C] [IsFractionRing B C] [MulSemiringAction G C] :
    Prop where
  smul_algebraMap_F : ∀ (g : G) (c : F), g • (algebraMap F B c) = algebraMap F B c
  invariant_mem_range : ∀ b : B, (∀ g : G, g • b = b) → ∃ e : E, algebraMap E B e = b
  smul_algebraMap_frac : ∀ (g : G) (b : B), g • (algebraMap B C b) = algebraMap B C (g • b)
  frac_invariant_descends : ∀ x : C, (∀ g : G, g • x = x) →
    ∃ e : E, algebraMap B C (algebraMap E B e) = x
  isUnit_of_stable_line : ∀ b : B, b ≠ 0 →
    (∀ g : G, ∃ c : F, g • b = algebraMap F B c * b) → IsUnit b

/-! ## §5.2 Properties of admissible representations (Theorem 5.2.1)

Throughout, `hreg : FGRegular F G B E C` carries the `(F,G)`-regularity of `B` and
`hE` carries `E ⊆ B^G` (so `E = B^G` via `hreg.invariant_mem_range`); `A` is the genuine
diagonal `G`-action on `B ⊗_F V` (pinned by `DiagAction.act_tmul`); `D_B E A hE` is the
genuine invariant submodule and `alphaV E A hE` the genuine comparison map.
`B`-admissibility of `V` is `Function.Bijective (alphaV E A hE)`. -/

section Admissible

variable {F : Type*} [Field F]
variable {G : Type*} [Group G]
variable {B : Type*} [CommRing B] [IsDomain B] [Algebra F B] [MulSemiringAction G B]
variable {E : Type*} [Field E] [Algebra E B]
variable {C : Type*} [Field C] [Algebra B C] [IsFractionRing B C] [MulSemiringAction G C]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [DistribMulAction G V]

section BrinonConrad_5_2_1

private theorem action_smul_F (A : DiagAction F G B V)
    (hreg : FGRegular F G B E C)
    (g : G) (c : F) (v : V) : g • (c • v) = c • (g • v) := by
  letI : Module.Free F B := Module.Free.of_divisionRing F B
  letI : Module.FaithfullyFlat F B := inferInstance
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := B) V
  have h' := congrArg (A.act g) (TensorProduct.tmul_smul c (1 : B) v)
  rw [map_smul, A.act_tmul, A.act_tmul] at h'
  simpa only [smul_one, one_smul, ← TensorProduct.tmul_smul] using h'

section FractionAction
variable [Algebra F C] [IsScalarTower F B C]

private theorem smul_algebraMap_F_frac (hreg : FGRegular F G B E C)
    (g : G) (c : F) : g • (algebraMap F C c) = algebraMap F C c := by
  rw [IsScalarTower.algebraMap_apply F B C, hreg.smul_algebraMap_frac,
    hreg.smul_algebraMap_F]

private noncomputable def fracAct (A : DiagAction F G B V)
    (hreg : FGRegular F G B E C) (g : G) : (C ⊗[F] V) →+ (C ⊗[F] V) :=
  let fC : C →ₗ[F] C :=
    { toFun := fun c : C => g • c
      map_add' := smul_add g
      map_smul' := by
        intro c x
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
          smul_algebraMap_F_frac hreg]
        rfl }
  let fV : V →ₗ[F] V :=
    { toFun := fun v : V => g • v
      map_add' := smul_add g
      map_smul' := action_smul_F A hreg g }
  (TensorProduct.map fC fV).toAddMonoidHom

@[simp] private theorem fracAct_tmul (A : DiagAction F G B V)
    (hreg : FGRegular F G B E C) (g : G) (c : C) (v : V) :
    fracAct A hreg g (c ⊗ₜ[F] v) = (g • c) ⊗ₜ[F] (g • v) := by
  simp [fracAct]

private theorem fracAct_smul (A : DiagAction F G B V)
    (hreg : FGRegular F G B E C) (g : G) (c : C) (x : C ⊗[F] V) :
    fracAct A hreg g (c • x) = (g • c) • fracAct A hreg g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c' v =>
      rw [TensorProduct.smul_tmul', fracAct_tmul, fracAct_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_mul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end FractionAction

section FractionAction
variable [Algebra F C] [IsScalarTower F B C]

private noncomputable def fracMap : (B ⊗[F] V) →ₗ[F] (C ⊗[F] V) :=
  TensorProduct.map (IsScalarTower.toAlgHom F B C).toLinearMap LinearMap.id

@[simp] private theorem fracMap_tmul (b : B) (v : V) :
    (fracMap (C := C) (b ⊗ₜ[F] v)) = (algebraMap B C b) ⊗ₜ[F] v := rfl

private theorem fracMap_injective :
    Function.Injective (fracMap (F := F) (B := B) (V := V) (C := C)) := by
  letI : Module.Free F V := Module.Free.of_divisionRing F V
  letI : Module.Flat F V := Module.Flat.of_free
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (IsScalarTower.toAlgHom F B C).toLinearMap (IsFractionRing.injective B C)

private noncomputable def fracMapB : (B ⊗[F] V) →ₗ[B] (C ⊗[F] V) :=
  { toFun := fracMap
    map_add' := by intro x y; simp
    map_smul' := by
      intro b x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b' v =>
          simp only [TensorProduct.smul_tmul', fracMap_tmul]
          congr 1
          simp [Algebra.smul_def, smul_eq_mul, map_mul]
      | add x y hx hy => simp [smul_add, hx, hy] }

private theorem fracMap_act (A : DiagAction F G B V)
    (hreg : FGRegular F G B E C) (g : G) (x : B ⊗[F] V) :
    fracAct A hreg g (fracMap x) = fracMap (A.act g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [A.act_tmul, fracMap_tmul, fracMap_tmul, fracAct_tmul,
        hreg.smul_algebraMap_frac]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; simp

end FractionAction

section FractionInvariant
variable [Algebra F C] [IsScalarTower F B C]
variable [Algebra E C] [IsScalarTower E B C]

private theorem frac_fixed_descends (hreg : FGRegular F G B E C)
    (c : C) (hc : ∀ g : G, g • c = c) :
    ∃ e : E, algebraMap E C e = c := by
  obtain ⟨e, he⟩ := hreg.frac_invariant_descends c hc
  exact ⟨e, by simpa only [IsScalarTower.algebraMap_apply E B C] using he⟩

private noncomputable def invariantFracMap
    (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e) :
    D_B E A hE →ₗ[E] C ⊗[F] V :=
  { toFun := fun d => fracMap (d : B ⊗[F] V)
    map_add' := by intro x y; simp
    map_smul' := by
      intro e d
      change fracMap ((e : E) • (d : B ⊗[F] V)) =
        e • fracMap (d : B ⊗[F] V)
      induction (d : B ⊗[F] V) using TensorProduct.induction_on with
      | zero => simp
      | tmul b v =>
          simp only [TensorProduct.smul_tmul', fracMap_tmul]
          congr 1
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply E B C, map_mul]
      | add x y hx hy => simp [smul_add, hx, hy] }

private theorem invariantFracMap_injective
    (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e) :
    Function.Injective (invariantFracMap (C := C) A hE) := by
  exact (fracMap_injective (C := C) (V := V)).comp (D_B E A hE).subtype_injective

private theorem invariantFrac_independent_C
    (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → D_B E A hE) (hv : LinearIndependent E v) :
    LinearIndependent C (fun i => invariantFracMap (C := C) A hE (v i)) := by
  have hEind : LinearIndependent E
      (fun i => invariantFracMap (C := C) A hE (v i)) :=
    hv.map' (invariantFracMap (C := C) A hE)
      (LinearMap.ker_eq_bot.mpr (invariantFracMap_injective (C := C) A hE))
  apply NT0139Proof.independent_fixed_vectors
    (fun i => invariantFracMap (C := C) A hE (v i)) hEind
    (fun g c => g • c) (fun g => smul_one g)
    (fracAct A hreg) (fracAct_smul A hreg)
    (frac_fixed_descends hreg)
  intro g i
  change fracAct A hreg g (fracMap (v i : B ⊗[F] V)) =
    fracMap (v i : B ⊗[F] V)
  rw [fracMap_act A hreg g]
  exact congrArg fracMap ((v i).property g)

private theorem invariantFrac_independent_C_any
    (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    {ι : Type*} (v : ι → D_B E A hE) (hv : LinearIndependent E v) :
    LinearIndependent C (fun i => invariantFracMap (C := C) A hE (v i)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  exact invariantFrac_independent_C A hE hreg (fun i : s => v i)
    (hv.comp Subtype.val Subtype.val_injective)

end FractionInvariant

private theorem invariants_finite_and_finrank_le
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C) (A : DiagAction F G B V) :
    Module.Finite E (D_B E A hE) ∧
    Module.finrank E (D_B E A hE) ≤ Module.finrank F V := by
  classical
  let algFC : Algebra F C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap F B))
  letI : SMul F C := algFC.toSMul
  letI : Algebra F C := algFC
  letI : IsScalarTower F B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let algEC : Algebra E C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap E B))
  letI : SMul E C := algEC.toSMul
  letI : Algebra E C := algEC
  letI : IsScalarTower E B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let β := Module.Basis.ofVectorSpace E (D_B E A hE)
  have hLI : LinearIndependent C
      (fun i : Module.Basis.ofVectorSpaceIndex E (D_B E A hE) =>
        invariantFracMap (C := C) A hE (β i)) :=
    invariantFrac_independent_C_any A hE hreg β β.linearIndependent
  letI : Finite (Module.Basis.ofVectorSpaceIndex E (D_B E A hE)) := hLI.finite
  letI : Fintype (Module.Basis.ofVectorSpaceIndex E (D_B E A hE)) := Fintype.ofFinite _
  letI : Module.Finite E (D_B E A hE) := Module.Finite.of_basis β
  letI : Module.Free F V := Module.Free.of_divisionRing F V
  have hle := hLI.fintype_card_le_finrank
  rw [Module.finrank_baseChange] at hle
  exact ⟨inferInstance, by simpa [Module.finrank_eq_card_basis β] using hle⟩

private theorem alphaV_injective
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C) (A : DiagAction F G B V) :
    Function.Injective (alphaV E A hE) := by
  classical
  let algFC : Algebra F C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap F B))
  letI : SMul F C := algFC.toSMul
  letI : Algebra F C := algFC
  letI : IsScalarTower F B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let algEC : Algebra E C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap E B))
  letI : SMul E C := algEC.toSMul
  letI : Algebra E C := algEC
  letI : IsScalarTower E B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let β := Module.Basis.ofVectorSpace E (D_B E A hE)
  apply LinearMap.injective_of_linearIndependent (v := β.baseChange B)
  · exact (β.baseChange B).span_eq
  · change LinearIndependent B
      (fun i => alphaV E A hE ((β.baseChange B) i))
    have hC := invariantFrac_independent_C_any A hE hreg β β.linearIndependent
    have hB : LinearIndependent B
        (fun i => invariantFracMap (C := C) A hE (β i)) :=
      hC.restrict_scalars (by
        simpa [Algebra.smul_def] using (IsFractionRing.injective B C))
    apply LinearIndependent.of_comp (fracMapB (C := C))
    simpa [Module.Basis.baseChange_apply, invariantFracMap, fracMapB] using hB

private theorem stable_det_of_matrix_relation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι B) (R : G → Matrix ι ι F)
    (hrel : ∀ g : G,
      W.map (MulSemiringAction.toRingHom G B g) =
        (R g).map (algebraMap F B) * W) :
    ∀ g : G, ∃ c : F, g • W.det = algebraMap F B c * W.det := by
  intro g
  refine ⟨(R g).det, ?_⟩
  calc
    g • W.det = (W.map (MulSemiringAction.toRingHom G B g)).det := by
      simpa [Matrix.map, RingHom.mapMatrix, MulSemiringAction.toRingHom_apply] using
        (MulSemiringAction.toRingHom G B g).map_det W
    _ = ((R g).map (algebraMap F B) * W).det := by rw [hrel g]
    _ = algebraMap F B (R g).det * W.det := by
      rw [Matrix.det_mul]
      congr 1
      simpa [Matrix.map, RingHom.mapMatrix] using
        ((algebraMap F B).map_det (R g)).symm

private theorem act_basis_coordinate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : DiagAction F G B V) (γ : Module.Basis ι F V)
    (g : G) (y : B ⊗[F] V) (i : ι) :
    ((γ.baseChange B).repr (A.act g y)) i =
      ∑ j : ι, (algebraMap F B ((γ.repr (g • γ j)) i)) *
        (g • ((γ.baseChange B).repr y j)) := by
  let β := γ.baseChange B
  have hact : A.act g y = ∑ j, (g • (β.repr y) j) • A.act g (β j) := by
    calc
      _ = A.act g (∑ j, (β.repr y) j • β j) := by rw [β.sum_repr]
      _ = ∑ j, A.act g ((β.repr y) j • β j) := by rw [map_sum]
      _ = _ := by apply Finset.sum_congr rfl; intro j hj; exact A.act_smul g _ _
  rw [hact, map_sum]
  simp only [map_smul, β]
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Module.Basis.baseChange_apply, A.act_tmul, smul_one,
    Module.Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def, mul_comm]

private theorem invariant_matrix_relation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : DiagAction F G B V) (hreg : FGRegular F G B E C)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (γ : Module.Basis ι F V) (w : ι → D_B E A hE) :
    let W : Matrix ι ι B := fun i j => ((γ.baseChange B).repr (w j : B ⊗[F] V)) i
    let R : G → Matrix ι ι F := fun g i j => (γ.repr (g⁻¹ • γ j)) i
    ∀ g : G, W.map (MulSemiringAction.toRingHom G B g) =
      (R g).map (algebraMap F B) * W := by
  intro W R g
  ext i j
  have h := act_basis_coordinate A γ g⁻¹ (w j : B ⊗[F] V) i
  rw [(w j).property g⁻¹] at h
  have hg := congrArg (fun b : B => g • b) h
  change (MulSemiringAction.toRingHom G B g) _ =
    (MulSemiringAction.toRingHom G B g) _ at hg
  rw [map_sum] at hg
  simp only [map_mul, MulSemiringAction.toRingHom_apply,
    hreg.smul_algebraMap_F, smul_inv_smul] at hg
  simpa [W, R, Matrix.map_apply, Matrix.mul_apply, mul_comm] using hg

set_option maxHeartbeats 800000 in
private theorem fracMap_basis_repr
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Algebra F C] [IsScalarTower F B C]
    (γ : Module.Basis ι F V) (x : B ⊗[F] V) (i : ι) :
    ((γ.baseChange C).repr (fracMap (C := C) x)) i =
      algebraMap B C (((γ.baseChange B).repr x) i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      simp only [fracMap_tmul]
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
      simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply, map_mul]
      rw [IsScalarTower.algebraMap_apply F B C]
  | add x y hx hy => simp [hx, hy]

set_option maxHeartbeats 800000 in
private theorem invariant_coordinate_det_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : DiagAction F G B V)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (γ : Module.Basis ι F V) (w : ι → D_B E A hE)
    (hw : LinearIndependent E w) :
    (Matrix.of fun i j => ((γ.baseChange B).repr (w j : B ⊗[F] V)) i).det ≠ 0 := by
  let algFC : Algebra F C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap F B))
  letI : SMul F C := algFC.toSMul
  letI : Algebra F C := algFC
  letI : IsScalarTower F B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let algEC : Algebra E C := RingHom.toAlgebra ((algebraMap B C).comp (algebraMap E B))
  letI : SMul E C := algEC.toSMul
  letI : Algebra E C := algEC
  letI : IsScalarTower E B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let W : Matrix ι ι B := fun i j => ((γ.baseChange B).repr (w j : B ⊗[F] V)) i
  have hv : LinearIndependent C
      (fun j => invariantFracMap (C := C) A hE (w j)) :=
    invariantFrac_independent_C A hE hreg w hw
  have hvcoord : LinearIndependent C
      (fun j => (γ.baseChange C).repr (invariantFracMap (C := C) A hE (w j))) := by
    have hv' := ((γ.baseChange C).repr : (C ⊗[F] V) →ₗ[C] (ι →₀ C)).linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr (γ.baseChange C).repr.injective)
      (v := fun j => invariantFracMap (C := C) A hE (w j))
    exact hv'.mpr hv
  have heq : (fun j => (Finsupp.linearEquivFunOnFinite C C ι)
      ((γ.baseChange C).repr (invariantFracMap (C := C) A hE (w j)))) =
      (W.map (algebraMap B C)).col := by
    funext j
    ext i
    exact fracMap_basis_repr (C := C) γ (w j : B ⊗[F] V) i
  have hdet : (W.map (algebraMap B C)).det ≠ 0 := by
    have hcol : LinearIndependent C ((W.map (algebraMap B C)).col) := by
      rw [← heq]
      exact hvcoord.map' (Finsupp.linearEquivFunOnFinite C C ι).toLinearMap
        (LinearMap.ker_eq_bot.mpr (Finsupp.linearEquivFunOnFinite C C ι).injective)
    exact ((Matrix.isUnit_iff_isUnit_det (W.map (algebraMap B C))).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero
  intro hzero
  apply hdet
  change W.det = 0 at hzero
  change ((algebraMap B C).mapMatrix W).det = 0
  rw [← (algebraMap B C).map_det]
  simpa using congrArg (algebraMap B C) hzero

/-- [Thm 5.2.1(1)] For every finite-dimensional `F`-linear representation `V` of `G` (no
admissibility hypothesis): the comparison map `α_V` is injective, `D_B(V)` is
finite-dimensional with `dim_E D_B(V) ≤ dim_F V`, and equality holds if and only if `α_V`
is an isomorphism (`B`-admissibility of `V`). -/
theorem thm_5_2_1_i
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A : DiagAction F G B V) :
    Function.Injective (alphaV E A hE) ∧
    Module.Finite E (D_B E A hE) ∧
    Module.finrank E (D_B E A hE) ≤ Module.finrank F V ∧
    (Module.finrank E (D_B E A hE) = Module.finrank F V ↔
      Function.Bijective (alphaV E A hE)) := by
  classical
  have hfd := invariants_finite_and_finrank_le hE hreg A
  letI : Module.Finite E (D_B E A hE) := hfd.1
  have hinj := alphaV_injective hE hreg A
  refine ⟨hinj, inferInstance, hfd.2, ?_⟩
  constructor
  · intro hdim
    let β := Module.finBasis E (D_B E A hE)
    let γ := (Module.finBasis F V).reindex (Equiv.cast (congrArg Fin hdim.symm))
    let W : Matrix (Fin (Module.finrank E (D_B E A hE)))
        (Fin (Module.finrank E (D_B E A hE))) B :=
      fun i j => ((γ.baseChange B).repr (β j : B ⊗[F] V)) i
    let R : G → Matrix (Fin (Module.finrank E (D_B E A hE)))
        (Fin (Module.finrank E (D_B E A hE))) F :=
      fun g i j => (γ.repr (g⁻¹ • γ j)) i
    have hne : W.det ≠ 0 := by
      exact invariant_coordinate_det_ne_zero A hE hreg γ β β.linearIndependent
    have hstable := stable_det_of_matrix_relation W R
      (invariant_matrix_relation A hreg hE γ β)
    have hunit : IsUnit W.det := hreg.isUnit_of_stable_line W.det hne hstable
    have hmatrix : (LinearMap.toMatrix (β.baseChange B) (γ.baseChange B))
        (alphaV E A hE) = W := by
      ext i j
      simp [W, LinearMap.toMatrix_apply, Module.Basis.baseChange_apply]
    have hunit' : IsUnit ((LinearMap.toMatrix (β.baseChange B)
        (γ.baseChange B)) (alphaV E A hE)).det := by
      rw [hmatrix]
      exact hunit
    exact (LinearEquiv.ofIsUnitDet hunit').bijective
  · intro hbij
    have hrank := (LinearEquiv.ofBijective (alphaV E A hE) hbij).finrank_eq
    simpa [Module.finrank_baseChange, Module.finrank_tensorProduct,
      Module.finrank_self] using hrank

private theorem exact_of_bijective_vertical
    {R : Type*} [Semiring R]
    {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    [AddCommMonoid N₁] [AddCommMonoid N₂] [AddCommMonoid N₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    [Module R N₁] [Module R N₂] [Module R N₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (f' : N₁ →ₗ[R] N₂) (g' : N₂ →ₗ[R] N₃)
    (e₁ : M₁ →ₗ[R] N₁) (e₂ : M₂ →ₗ[R] N₂) (e₃ : M₃ →ₗ[R] N₃)
    (he₁ : Function.Bijective e₁) (he₂ : Function.Bijective e₂)
    (he₃ : Function.Bijective e₃)
    (hf : ∀ x, e₂ (f x) = f' (e₁ x))
    (hg : ∀ y, e₃ (g y) = g' (e₂ y))
    (hex : Function.Exact f' g') : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    have : g' (e₂ y) = 0 := by rw [← hg, hy]; simp
    obtain ⟨z, hz⟩ := (hex (e₂ y)).mp this
    obtain ⟨x, rfl⟩ := he₁.2 z
    refine ⟨x, he₂.1 ?_⟩
    rw [hf, hz]
  · rintro ⟨x, rfl⟩
    apply he₃.1
    rw [hg, hf]
    simpa using (hex (f' (e₁ x))).mpr ⟨e₁ x, rfl⟩

private theorem alphaV_naturality
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [DistribMulAction G V₁]
    [AddCommGroup V₂] [Module F V₂] [DistribMulAction G V₂]
    (A₁ : DiagAction F G B V₁) (A₂ : DiagAction F G B V₂)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (f : V₁ →ₗ[F] V₂) (Df : D_B E A₁ hE →ₗ[E] D_B E A₂ hE)
    (hDf : ∀ d : D_B E A₁ hE,
      (Df d : B ⊗[F] V₂) = LinearMap.baseChange B f (d : B ⊗[F] V₁)) :
    ∀ x, alphaV E A₂ hE (LinearMap.baseChange B Df x) =
      LinearMap.baseChange B f (alphaV E A₁ hE x) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b d => simp [hDf, alphaV_tmul]
  | add x y hx hy => simp [hx, hy]

private theorem baseChange_act_naturality
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [DistribMulAction G V₁]
    [AddCommGroup V₂] [Module F V₂] [DistribMulAction G V₂]
    (A₁ : DiagAction F G B V₁) (A₂ : DiagAction F G B V₂)
    (f : V₁ →ₗ[F] V₂) (hf : ∀ (g : G) (x : V₁), f (g • x) = g • f x) :
    ∀ (g : G) (x : B ⊗[F] V₁),
      LinearMap.baseChange B f (A₁.act g x) = A₂.act g (LinearMap.baseChange B f x) := by
  intro g x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [A₁.act_tmul, A₂.act_tmul, hf]
  | add x y hx hy => simp [hx, hy]

private noncomputable def invariantMap
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [DistribMulAction G V₁]
    [AddCommGroup V₂] [Module F V₂] [DistribMulAction G V₂]
    (A₁ : DiagAction F G B V₁) (A₂ : DiagAction F G B V₂)
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (f : V₁ →ₗ[F] V₂) (hf : ∀ (g : G) (x : V₁), f (g • x) = g • f x) :
    D_B E A₁ hE →ₗ[E] D_B E A₂ hE :=
  { toFun := fun d => ⟨LinearMap.baseChange B f (d : B ⊗[F] V₁), fun g => by
      rw [← baseChange_act_naturality A₁ A₂ f hf, d.property g]⟩
    map_add' := by intro x y; ext; simp
    map_smul' := by intro e x; ext; simp }

/-- [Thm 5.2.1(2), first clause] `D_B` is exact and faithful on the category of
`B`-admissible representations.  Given a `G`-equivariant short exact sequence
`0 → V' →[i] V →[p] V'' → 0` of finite-dimensional representations, all three
`B`-admissible, and given the induced maps `Di`, `Dp` on invariants (pinned as the
restrictions of `1_B ⊗ i` and `1_B ⊗ p` by `hDi`, `hDp`), the sequence
`0 → D_B(V') → D_B(V) → D_B(V'') → 0` is exact: `Di` injective, `range Di = ker Dp`, and
`Dp` **surjective** (right-exactness is where admissibility enters).  Faithfulness is the
final conjunct: for every `G`-equivariant `f : V' → V`, the induced map `Df` on
invariants (pinned by the same recipe) is nonzero whenever `f` is nonzero. -/
theorem thm_5_2_1_ii_exact
    {V' V'' : Type*}
    [AddCommGroup V'] [Module F V'] [Module.Finite F V'] [DistribMulAction G V']
    [AddCommGroup V''] [Module F V''] [Module.Finite F V''] [DistribMulAction G V'']
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A' : DiagAction F G B V') (A : DiagAction F G B V) (A'' : DiagAction F G B V'')
    (i : V' →ₗ[F] V) (p : V →ₗ[F] V'')
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    (hiG : ∀ (g : G) (x : V'), i (g • x) = g • i x)
    (hpG : ∀ (g : G) (x : V), p (g • x) = g • p x)
    (hadm' : Function.Bijective (alphaV E A' hE))
    (hadm : Function.Bijective (alphaV E A hE))
    (hadm'' : Function.Bijective (alphaV E A'' hE))
    (Di : D_B E A' hE →ₗ[E] D_B E A hE)
    (Dp : D_B E A hE →ₗ[E] D_B E A'' hE)
    (hDi : ∀ d : D_B E A' hE,
      (Di d : B ⊗[F] V) = LinearMap.baseChange B i (d : B ⊗[F] V'))
    (hDp : ∀ d : D_B E A hE,
      (Dp d : B ⊗[F] V'') = LinearMap.baseChange B p (d : B ⊗[F] V)) :
    Function.Injective Di ∧
    LinearMap.range Di = LinearMap.ker Dp ∧
    Function.Surjective Dp ∧
    (∀ f : V' →ₗ[F] V, (∀ (g : G) (x : V'), f (g • x) = g • f x) →
      ∀ Df : D_B E A' hE →ₗ[E] D_B E A hE,
        (∀ d : D_B E A' hE,
          (Df d : B ⊗[F] V) = LinearMap.baseChange B f (d : B ⊗[F] V')) →
        f ≠ 0 → Df ≠ 0) := by
  classical
  letI : Module.Free E B := Module.Free.of_divisionRing E B
  letI : Module.FaithfullyFlat E B := inferInstance
  letI : Module.Free F B := Module.Free.of_divisionRing F B
  letI : Module.Flat F B := inferInstance
  have hiB : Function.Injective (LinearMap.baseChange B i) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i hi
  have hpB : Function.Surjective (LinearMap.baseChange B p) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective B hp
  have hexF : Function.Exact i p := by
    rw [LinearMap.exact_iff]
    exact hexact.symm
  have hexB : Function.Exact (LinearMap.baseChange B i) (LinearMap.baseChange B p) := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact B hexF
  have hDiB : Function.Injective (LinearMap.baseChange B Di) := by
    intro x y hxy
    apply hadm'.1
    apply hiB
    rw [← alphaV_naturality A' A hE i Di hDi x,
      ← alphaV_naturality A' A hE i Di hDi y, hxy]
  have hDpB : Function.Surjective (LinearMap.baseChange B Dp) := by
    intro z
    obtain ⟨y, hy⟩ := hpB (alphaV E A'' hE z)
    obtain ⟨x, hx⟩ := hadm.2 y
    refine ⟨x, hadm''.1 ?_⟩
    rw [alphaV_naturality A A'' hE p Dp hDp, hx, hy]
  have hexDB : Function.Exact (LinearMap.baseChange B Di) (LinearMap.baseChange B Dp) :=
    exact_of_bijective_vertical _ _ _ _
      (alphaV E A' hE) (alphaV E A hE) (alphaV E A'' hE)
      hadm' hadm hadm''
      (alphaV_naturality A' A hE i Di hDi)
      (alphaV_naturality A A'' hE p Dp hDp) hexB
  have hiD : Function.Injective Di :=
    (Module.FaithfullyFlat.lTensor_injective_iff_injective E B Di).mp (by
      simpa [LinearMap.baseChange_eq_ltensor] using hDiB)
  have hpD : Function.Surjective Dp :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E B Dp).mp (by
      simpa [LinearMap.baseChange_eq_ltensor] using hDpB)
  have hexD : Function.Exact Di Dp :=
    (Module.FaithfullyFlat.lTensor_exact_iff_exact E B Di Dp).mp (by
      simpa [LinearMap.baseChange_eq_ltensor] using hexDB)
  refine ⟨hiD, hexD.linearMap_ker_eq.symm, hpD, ?_⟩
  intro f hfG Df hDf hfzero hDfzero
  apply hfzero
  have hbase : LinearMap.baseChange B f = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := hadm'.2 y
    rw [← alphaV_naturality A' A hE f Df hDf, hDfzero]
    simp
  apply LinearMap.ext
  intro x
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := B) V
  have hx := LinearMap.congr_fun hbase (1 ⊗ₜ[F] x)
  simpa using hx

/-- [Thm 5.2.1(2), second clause] Subrepresentations and quotients of a `B`-admissible
representation are `B`-admissible: given a `G`-equivariant short exact sequence
`0 → V' →[i] V →[p] V'' → 0` of finite-dimensional representations with `V`
`B`-admissible, both `V'` and `V''` are `B`-admissible (their genuine comparison maps,
for the pinned diagonal actions `A'`, `A''`, are bijective). -/
theorem thm_5_2_1_ii_subquot
    {V' V'' : Type*}
    [AddCommGroup V'] [Module F V'] [Module.Finite F V'] [DistribMulAction G V']
    [AddCommGroup V''] [Module F V''] [Module.Finite F V''] [DistribMulAction G V'']
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A' : DiagAction F G B V') (A : DiagAction F G B V) (A'' : DiagAction F G B V'')
    (i : V' →ₗ[F] V) (p : V →ₗ[F] V'')
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    (hiG : ∀ (g : G) (x : V'), i (g • x) = g • i x)
    (hpG : ∀ (g : G) (x : V), p (g • x) = g • p x)
    (hadm : Function.Bijective (alphaV E A hE)) :
    Function.Bijective (alphaV E A' hE) ∧ Function.Bijective (alphaV E A'' hE) := by
  classical
  let Di := invariantMap A' A hE i hiG
  let Dp := invariantMap A A'' hE p hpG
  have hDi (d : D_B E A' hE) :
      (Di d : B ⊗[F] V) = LinearMap.baseChange B i (d : B ⊗[F] V') := rfl
  have hDp (d : D_B E A hE) :
      (Dp d : B ⊗[F] V'') = LinearMap.baseChange B p (d : B ⊗[F] V) := rfl
  have hfd' := invariants_finite_and_finrank_le hE hreg A'
  have hfd := invariants_finite_and_finrank_le hE hreg A
  have hfd'' := invariants_finite_and_finrank_le hE hreg A''
  letI : Module.Finite E (D_B E A' hE) := hfd'.1
  letI : Module.Finite E (D_B E A hE) := hfd.1
  letI : Module.Finite E (D_B E A'' hE) := hfd''.1
  letI : Module.Free F B := Module.Free.of_divisionRing F B
  letI : Module.Flat F B := inferInstance
  have hiB : Function.Injective (LinearMap.baseChange B i) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i hi
  have hiD : Function.Injective Di := by
    intro x y hxy
    apply Subtype.ext
    apply hiB
    rw [← hDi x, ← hDi y, hxy]
  have hexD : Function.Exact Di Dp := by
    intro y
    constructor
    · intro hy
      have hyp : LinearMap.baseChange B p (y : B ⊗[F] V) = 0 := by
        rw [← hDp y, hy]
        rfl
      rw [LinearMap.baseChange_eq_ltensor] at hyp
      have hexF : Function.Exact i p := by
        rw [LinearMap.exact_iff]
        exact hexact.symm
      have hexB : Function.Exact (LinearMap.baseChange B i) (LinearMap.baseChange B p) := by
        rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
        exact Module.Flat.lTensor_exact B hexF
      obtain ⟨z, hz⟩ := (hexB (y : B ⊗[F] V)).mp hyp
      -- A preimage under the injective base change map is invariant.
      have hzfix : ∀ g : G, A'.act g z = z := by
        intro g
        apply hiB
        rw [baseChange_act_naturality A' A i hiG, hz, (y.property g), ← hz]
      let z' : D_B E A' hE := ⟨z, hzfix⟩
      refine ⟨z', Subtype.ext ?_⟩
      exact hDi z' |>.trans hz
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      rw [hDp, hDi]
      have hpcomp : p.comp i = 0 := by
        apply LinearMap.ext
        intro x
        have hx : i x ∈ LinearMap.ker p := hexact ▸ LinearMap.mem_range_self i x
        exact hx
      change (LinearMap.baseChange B p ∘ₗ LinearMap.baseChange B i) (x : B ⊗[F] V') = 0
      rw [← LinearMap.baseChange_comp, hpcomp]
      simp
  have hdimV : Module.finrank F V = Module.finrank F V' + Module.finrank F V'' := by
    have hnull := p.finrank_range_add_finrank_ker
    have hrange : p.range = ⊤ := LinearMap.range_eq_top_of_surjective p hp
    rw [hrange, finrank_top, ← hexact,
      LinearMap.finrank_range_of_inj hi] at hnull
    omega
  have hnullD := Dp.finrank_range_add_finrank_ker
  rw [hexD.linearMap_ker_eq, LinearMap.finrank_range_of_inj hiD] at hnullD
  have hdim : Module.finrank E (D_B E A hE) = Module.finrank F V :=
    (thm_5_2_1_i hE hreg A).2.2.2.mpr hadm
  have hrangeDp : Module.finrank E Dp.range ≤ Module.finrank E (D_B E A'' hE) :=
    Submodule.finrank_le Dp.range
  have hsum_le : Module.finrank E (D_B E A hE) ≤
      Module.finrank E (D_B E A' hE) + Module.finrank E (D_B E A'' hE) := by
    omega
  have hsum_eq : Module.finrank E (D_B E A' hE) + Module.finrank E (D_B E A'' hE) =
      Module.finrank F V' + Module.finrank F V'' := by
    omega
  have hdim' : Module.finrank E (D_B E A' hE) = Module.finrank F V' := by omega
  have hdim'' : Module.finrank E (D_B E A'' hE) = Module.finrank F V'' := by omega
  exact ⟨(thm_5_2_1_i hE hreg A').2.2.2.mp hdim',
    (thm_5_2_1_i hE hreg A'').2.2.2.mp hdim''⟩

/-- [Thm 5.2.1(3), tensor products] For `B`-admissible `V₁, V₂`, the tensor product
`V₁ ⊗_F V₂` (with the diagonal `G`-action, carried as an instance and pinned on pure
tensors by `hsmul₁₂`) is `B`-admissible, and the natural map
`D_B(V₁) ⊗_E D_B(V₂) → D_B(V₁ ⊗_F V₂)` is an isomorphism.  The natural map is carried as
`t` and pinned by `ht`: on `d₁ ⊗ d₂` it is multiplication of invariant tensors, i.e. the
image of `d₁ ⊗_B d₂` under the canonical isomorphism
`(B ⊗_F V₁) ⊗_B (B ⊗_F V₂) ≃ B ⊗_F (V₁ ⊗_F V₂)`. -/
theorem thm_5_2_1_iii_tensor
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁] [DistribMulAction G V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂] [DistribMulAction G V₂]
    [DistribMulAction G (V₁ ⊗[F] V₂)]
    (hsmul₁₂ : ∀ (g : G) (v₁ : V₁) (v₂ : V₂),
      g • (v₁ ⊗ₜ[F] v₂) = (g • v₁) ⊗ₜ[F] (g • v₂))
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A₁ : DiagAction F G B V₁) (A₂ : DiagAction F G B V₂)
    (A₁₂ : DiagAction F G B (V₁ ⊗[F] V₂))
    (hadm₁ : Function.Bijective (alphaV E A₁ hE))
    (hadm₂ : Function.Bijective (alphaV E A₂ hE))
    (t : (D_B E A₁ hE) ⊗[E] (D_B E A₂ hE) →ₗ[E] D_B E A₁₂ hE)
    (ht : ∀ (d₁ : D_B E A₁ hE) (d₂ : D_B E A₂ hE),
      (t (d₁ ⊗ₜ[E] d₂) : B ⊗[F] (V₁ ⊗[F] V₂)) =
        (TensorProduct.AlgebraTensorModule.distribBaseChange F B V₁ V₂).symm
          ((d₁ : B ⊗[F] V₁) ⊗ₜ[B] (d₂ : B ⊗[F] V₂))) :
    Function.Bijective (alphaV E A₁₂ hE) ∧ Function.Bijective t := by
  letI : Module.Free E B := Module.Free.of_divisionRing E B
  letI : Module.FaithfullyFlat E B := inferInstance
  let f : (B ⊗[E] ((D_B E A₁ hE) ⊗[E] (D_B E A₂ hE))) →ₗ[B]
      (B ⊗[F] (V₁ ⊗[F] V₂)) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange F B V₁ V₂).symm.toLinearMap ∘ₗ
      (TensorProduct.map (alphaV E A₁ hE) (alphaV E A₂ hE)) ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange E B
        (D_B E A₁ hE) (D_B E A₂ hE)).toLinearMap
  have hf : Function.Bijective f := by
    exact (TensorProduct.AlgebraTensorModule.distribBaseChange F B V₁ V₂).symm.bijective.comp
      ((TensorProduct.map_bijective hadm₁ hadm₂).comp
        (TensorProduct.AlgebraTensorModule.distribBaseChange E B
          (D_B E A₁ hE) (D_B E A₂ hE)).bijective)
  have hfac : (alphaV E A₁₂ hE) ∘ₗ (LinearMap.baseChange B t) = f := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul d₁ d₂ =>
            change b • (t (d₁ ⊗ₜ[E] d₂) : B ⊗[F] (V₁ ⊗[F] V₂)) = _
            rw [ht]
            change b • _ = (TensorProduct.AlgebraTensorModule.distribBaseChange F B V₁ V₂).symm
              (((b ⊗ₜ[E] d₁ : B ⊗[E] D_B E A₁ hE) |> alphaV E A₁ hE) ⊗ₜ[B]
                ((1 ⊗ₜ[E] d₂ : B ⊗[E] D_B E A₂ hE) |> alphaV E A₂ hE))
            simp only [alphaV_tmul, one_smul]
            rw [← LinearEquiv.map_smul]
            congr 1
        | add z₁ z₂ hz₁ hz₂ =>
            simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (.+.) hz₁ hz₂
    | add x y hx hy => simp [map_add, hx, hy]
  have ha₁₂_inj : Function.Injective (alphaV E A₁₂ hE) :=
    alphaV_injective hE hreg A₁₂
  have htb_inj : Function.Injective (LinearMap.baseChange B t) := by
    intro x y hxy
    apply hf.1
    rw [← hfac]
    exact congrArg (alphaV E A₁₂ hE) hxy
  have ha₁₂_surj : Function.Surjective (alphaV E A₁₂ hE) := by
    intro y
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨LinearMap.baseChange B t x, by simpa [← hfac] using hx⟩
  have ha₁₂ : Function.Bijective (alphaV E A₁₂ hE) :=
    ⟨ha₁₂_inj, ha₁₂_surj⟩
  have htb_surj : Function.Surjective (LinearMap.baseChange B t) := by
    intro y
    obtain ⟨x, hx⟩ := hf.2 (alphaV E A₁₂ hE y)
    refine ⟨x, ha₁₂.1 ?_⟩
    simpa [← hfac] using hx
  have ht_inj : Function.Injective t := by
    letI : AddCommGroup ((D_B E A₁ hE) ⊗[E] (D_B E A₂ hE)) :=
      Module.addCommMonoidToAddCommGroup E
    exact (Module.FaithfullyFlat.lTensor_injective_iff_injective E B t).mp (by
      simpa only [LinearMap.baseChange_eq_ltensor] using htb_inj)
  have ht_surj : Function.Surjective t := by
    letI : AddCommGroup ((D_B E A₁ hE) ⊗[E] (D_B E A₂ hE)) :=
      Module.addCommMonoidToAddCommGroup E
    exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E B t).mp (by
      simpa only [LinearMap.baseChange_eq_ltensor] using htb_surj)
  exact ⟨ha₁₂, ht_inj, ht_surj⟩


set_option maxHeartbeats 800000 in
@[simp] private theorem pairB_tmul
    (b b' : B) (v : V) (f : Module.Dual F V) :
    pairB (B := B) (b ⊗ₜ[F] v) (b' ⊗ₜ[F] f) =
      b * b' * algebraMap F B (f v) := by
  simp [pairB, evB, Algebra.smul_def, mul_comm]

private theorem pairB_eq_baseChangeDual
    (y : B ⊗[F] (Module.Dual F V)) (x : B ⊗[F] V) :
    pairB x y =
      (TensorProduct.isBaseChange F V B).toDualBaseChange y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
      | tmul b' f =>
          rw [pairB_tmul]
          have ht := (TensorProduct.isBaseChange F V B).toDualBaseChange_tmul b' f v
          have hs := congrArg
            ((TensorProduct.isBaseChange F V B).toDualBaseChange (b' ⊗ₜ[F] f))
            (TensorProduct.smul_tmul' b (1 : B) v)
          have ht' : (TensorProduct.isBaseChange F V B).toDualBaseChange
              (b' ⊗ₜ[F] f) (1 ⊗ₜ[F] v) = b' * algebraMap F B (f v) := by
            simpa using ht
          calc
            _ = b * (b' * algebraMap F B (f v)) := by rw [mul_assoc]
            _ = b • ((TensorProduct.isBaseChange F V B).toDualBaseChange
                (b' ⊗ₜ[F] f) (1 ⊗ₜ[F] v)) := by rw [ht']; rfl
            _ = _ := by simpa [smul_eq_mul] using hs

private noncomputable def pairBEquiv :
    (B ⊗[F] (Module.Dual F V)) ≃ₗ[B] Module.Dual B (B ⊗[F] V) :=
  (TensorProduct.isBaseChange F V B).toDualBaseChange

@[simp] private theorem pairBEquiv_apply
    (y : B ⊗[F] (Module.Dual F V)) (x : B ⊗[F] V) :
    pairBEquiv (F := F) (B := B) (V := V) y x = pairB x y := by
  exact (pairB_eq_baseChangeDual y x).symm

private theorem pairB_act
    [DistribMulAction G (Module.Dual F V)]
    (hsmulDual : ∀ (g : G) (ℓ : Module.Dual F V) (v : V),
      (g • ℓ) v = ℓ (g⁻¹ • v))
    (hreg : FGRegular F G B E C)
    (A : DiagAction F G B V)
    (Adual : DiagAction F G B (Module.Dual F V))
    (g : G) (x : B ⊗[F] V) (y : B ⊗[F] (Module.Dual F V)) :
    pairB (A.act g x) (Adual.act g y) = g • pairB x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
      | tmul b' f =>
          rw [A.act_tmul, Adual.act_tmul, pairB_tmul, pairB_tmul]
          rw [hsmulDual g f (g • v), inv_smul_smul]
          simp only [smul_mul', hreg.smul_algebraMap_F]

set_option maxHeartbeats 800000 in
/-- [Thm 5.2.1(3), duality] If `V ≠ 0` is `B`-admissible then so is its dual
`V^∨ = Module.Dual F V` — with the contragredient `G`-action, carried as an instance and
pinned by `hsmulDual : (g • ℓ) v = ℓ (g⁻¹ • v)` — and the natural pairing
`D_B(V) ⊗_E D_B(V^∨) → D_B(F) = E` is a perfect duality.  The pairing is carried as
`pair` and pinned by `hpair` through the base-changed evaluation `pairB`
(`(b ⊗ v, b' ⊗ ℓ) ↦ b·b'·ℓ(v)`), so it is the canonical one; perfectness is stated as
bijectivity of both induced maps `D_B(V) → D_B(V^∨)^∨` and `D_B(V^∨) → D_B(V)^∨`. -/
theorem thm_5_2_1_iii_dual [Nontrivial V]
    [DistribMulAction G (Module.Dual F V)]
    (hsmulDual : ∀ (g : G) (ℓ : Module.Dual F V) (v : V), (g • ℓ) v = ℓ (g⁻¹ • v))
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A : DiagAction F G B V) (Adual : DiagAction F G B (Module.Dual F V))
    (hadm : Function.Bijective (alphaV E A hE))
    (pair : D_B E A hE →ₗ[E] D_B E Adual hE →ₗ[E] E)
    (hpair : ∀ (d : D_B E A hE) (d' : D_B E Adual hE),
      algebraMap E B (pair d d') =
        pairB (d : B ⊗[F] V) (d' : B ⊗[F] (Module.Dual F V))) :
    Function.Bijective (alphaV E Adual hE) ∧
    Function.Bijective pair ∧ Function.Bijective pair.flip := by
  classical
  letI : Module.Finite E (D_B E A hE) := (thm_5_2_1_i hE hreg A).2.1
  let a : (B ⊗[E] D_B E A hE) ≃ₗ[B] (B ⊗[F] V) :=
    LinearEquiv.ofBijective (alphaV E A hE) hadm
  let q (ell : Module.Dual E (D_B E A hE)) :
      Module.Dual B (B ⊗[F] V) :=
    ((TensorProduct.isBaseChange E (D_B E A hE) B).toDualBaseChange
      (1 ⊗ₜ[E] ell)).comp a.symm.toLinearMap
  let y (ell : Module.Dual E (D_B E A hE)) :
      B ⊗[F] Module.Dual F V :=
    (pairBEquiv (F := F) (B := B) (V := V)).symm (q ell)
  have hq_alpha (ell : Module.Dual E (D_B E A hE))
      (z : B ⊗[E] D_B E A hE) :
      q ell (alphaV E A hE z) =
        (TensorProduct.isBaseChange E (D_B E A hE) B).toDualBaseChange
          (1 ⊗ₜ[E] ell) z := by
    change (q ell) (a z) = _
    simp [q, a]
  have hq_tmul (ell : Module.Dual E (D_B E A hE)) (b : B)
      (d : D_B E A hE) :
      q ell (b • (d : B ⊗[F] V)) = b * algebraMap E B (ell d) := by
    rw [← alphaV_tmul, hq_alpha]
    have ht := (TensorProduct.isBaseChange E (D_B E A hE) B).toDualBaseChange_tmul
      (1 : B) ell d
    have hs := congrArg
      ((TensorProduct.isBaseChange E (D_B E A hE) B).toDualBaseChange (1 ⊗ₜ[E] ell))
      (TensorProduct.smul_tmul' b (1 : B) d)
    have ht' : (TensorProduct.isBaseChange E (D_B E A hE) B).toDualBaseChange
        (1 ⊗ₜ[E] ell) (1 ⊗ₜ[E] d) = algebraMap E B (ell d) := by
      simpa using ht
    calc
      _ = _ := by simpa [smul_eq_mul] using hs.symm
      _ = b * algebraMap E B (ell d) := by rw [ht']
  have hq_act (ell : Module.Dual E (D_B E A hE)) (g : G)
      (x : B ⊗[F] V) : q ell (A.act g x) = g • q ell x := by
    obtain ⟨z, rfl⟩ := hadm.2 x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂, smul_add]
    | tmul b d =>
        rw [alphaV_tmul, A.act_smul, d.property g, hq_tmul, hq_tmul,
          smul_mul', hE]
  have hy_pair (ell : Module.Dual E (D_B E A hE)) (x : B ⊗[F] V) :
      pairB x (y ell) = q ell x := by
    rw [← pairBEquiv_apply]
    simp [y]
  have hy_fixed (ell : Module.Dual E (D_B E A hE)) :
      ∀ g : G, Adual.act g (y ell) = y ell := by
    intro g
    apply (pairBEquiv (F := F) (B := B) (V := V)).injective
    apply LinearMap.ext
    intro x
    obtain ⟨x', rfl⟩ := (A.act g).surjective x
    rw [pairBEquiv_apply, pairBEquiv_apply, pairB_act hsmulDual hreg A Adual,
      hy_pair, hy_pair, hq_act]
  let s (ell : Module.Dual E (D_B E A hE)) : D_B E Adual hE :=
    ⟨y ell, hy_fixed ell⟩
  have hflip_s (ell : Module.Dual E (D_B E A hE)) : pair.flip (s ell) = ell := by
    ext d
    apply (algebraMap E B).injective
    change algebraMap E B (pair d (s ell)) = algebraMap E B (ell d)
    rw [hpair]
    change pairB (d : B ⊗[F] V) (y ell) = _
    rw [hy_pair]
    simpa using hq_tmul ell 1 d
  have hflip_surj : Function.Surjective pair.flip := by
    intro ell
    exact ⟨s ell, hflip_s ell⟩
  have hdimD : Module.finrank E (D_B E A hE) = Module.finrank F V :=
    (thm_5_2_1_i hE hreg A).2.2.2.mpr hadm
  have hdimDualV : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
    Subspace.dual_finrank_eq
  have hiDual := thm_5_2_1_i hE hreg Adual
  letI : Module.Finite E (D_B E Adual hE) := hiDual.2.1
  have hdimDdual_le : Module.finrank E (D_B E Adual hE) ≤ Module.finrank F V := by
    simpa [hdimDualV] using hiDual.2.2.1
  have hdimD_le : Module.finrank E (D_B E A hE) ≤
      Module.finrank E (D_B E Adual hE) := by
    have hrange : pair.flip.range = ⊤ := LinearMap.range_eq_top_of_surjective pair.flip hflip_surj
    have h := pair.flip.finrank_range_add_finrank_ker
    rw [hrange, finrank_top] at h
    have hdualdim : Module.finrank E (Module.Dual E (D_B E A hE)) =
        Module.finrank E (D_B E A hE) := Subspace.dual_finrank_eq
    rw [hdualdim] at h
    omega
  have hdimDdual : Module.finrank E (D_B E Adual hE) =
      Module.finrank F (Module.Dual F V) := by
    rw [hdimDualV]
    omega
  have hadmDual : Function.Bijective (alphaV E Adual hE) := hiDual.2.2.2.mp hdimDdual
  have hflip_inj : Function.Injective pair.flip := by
    intro d₁ d₂ heq
    have hzero : d₁ - d₂ ∈ pair.flip.ker := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    have hkerdim : Module.finrank E pair.flip.ker = 0 := by
      have h := pair.flip.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top_of_surjective pair.flip hflip_surj, finrank_top] at h
      have hdualdim : Module.finrank E (Module.Dual E (D_B E A hE)) =
          Module.finrank E (D_B E A hE) := Subspace.dual_finrank_eq
      rw [hdualdim, hdimD, ← hdimDualV, ← hdimDdual] at h
      omega
    have : d₁ - d₂ = 0 := by
      have hk : pair.flip.ker = ⊥ := Submodule.finrank_eq_zero.mp hkerdim
      rw [hk] at hzero
      exact hzero
    exact sub_eq_zero.mp this
  have hpair_inj : Function.Injective pair := by
    intro d₁ d₂ heq
    apply (Module.evalEquiv E (D_B E A hE)).injective
    ext ell
    obtain ⟨d', rfl⟩ := hflip_surj ell
    exact congrArg (fun f => f d') heq
  have hpair_surj : Function.Surjective pair := by
    let eflip : D_B E Adual hE ≃ₗ[E] Module.Dual E (D_B E A hE) :=
      LinearEquiv.ofBijective pair.flip ⟨hflip_inj, hflip_surj⟩
    intro L
    let dd : Module.Dual E (Module.Dual E (D_B E A hE)) := L.comp eflip.symm.toLinearMap
    let d : D_B E A hE := (Module.evalEquiv E (D_B E A hE)).symm dd
    refine ⟨d, ?_⟩
    ext d'
    change pair d d' = L d'
    have hd := LinearMap.congr_fun
      ((Module.evalEquiv E (D_B E A hE)).apply_symm_apply dd) (eflip d')
    calc
      pair d d' = (Module.evalEquiv E (D_B E A hE) d) (eflip d') := rfl
      _ = dd (eflip d') := hd
      _ = L d' := by simp [dd]
  exact ⟨hadmDual, ⟨hpair_inj, hpair_surj⟩, ⟨hflip_inj, hflip_surj⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- [Thm 5.2.1(3), exterior powers] If `V` is `B`-admissible and `r ≥ 1`, then `⋀^r V`
(Mathlib's `⋀[F]^r V`, with the induced `G`-action carried as an instance and pinned on
wedges of pure vectors by `hsmulExt : g • (v₁ ∧ ⋯ ∧ v_r) = (g•v₁) ∧ ⋯ ∧ (g•v_r)`) is
`B`-admissible, and the natural map `⋀^r_E D_B(V) → D_B(⋀^r V)` is an isomorphism.  The
natural map is carried as `extMap` and pinned by `hextMap`: composed with the (injective)
base change of the inclusion `⋀[F]^r V ⊆ ExteriorAlgebra F V`, it sends
`d₁ ∧ ⋯ ∧ d_r` to the product `d₁ ⋯ d_r` of the invariant tensors `dᵢ ∈ B ⊗_F V` inside
the `B`-algebra `B ⊗_F ExteriorAlgebra F V` — i.e. to their genuine wedge product. -/
theorem thm_5_2_1_iii_extpow (r : ℕ) (hr : 1 ≤ r)
    [DistribMulAction G (⋀[F]^r V)]
    (hsmulExt : ∀ (g : G) (v : Fin r → V),
      g • (exteriorPower.ιMulti F r v) = exteriorPower.ιMulti F r (fun j => g • v j))
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A : DiagAction F G B V) (Ar : DiagAction F G B (⋀[F]^r V))
    (hadm : Function.Bijective (alphaV E A hE))
    (extMap : (⋀[E]^r (D_B E A hE)) →ₗ[E] D_B E Ar hE)
    (hextMap : ∀ d : Fin r → D_B E A hE,
      LinearMap.baseChange B (⋀[F]^r V).subtype
          ((extMap (exteriorPower.ιMulti E r d) : B ⊗[F] (⋀[F]^r V))) =
        (List.ofFn fun j =>
          LinearMap.baseChange B (ExteriorAlgebra.ι F : V →ₗ[F] ExteriorAlgebra F V)
            ((d j : B ⊗[F] V))).prod) :
    Function.Bijective (alphaV E Ar hE) ∧ Function.Bijective extMap := by
  classical
  clear hr hsmulExt
  have hfd := invariants_finite_and_finrank_le hE hreg A
  letI : Module.Finite E (D_B E A hE) := hfd.1
  let β := Module.finBasis E (D_B E A hE)
  let γ := Module.finBasis F V
  let eD : (B ⊗[E] (⋀[E]^r (D_B E A hE))) ≃ₗ[B]
      (⋀[B]^r (B ⊗[E] (D_B E A hE))) :=
    NT0139Powers.exteriorBaseChangeEquiv (A := B) β r
  let eV : (B ⊗[F] (⋀[F]^r V)) ≃ₗ[B] (⋀[B]^r (B ⊗[F] V)) :=
    NT0139Powers.exteriorBaseChangeEquiv (A := B) γ r
  let f : (B ⊗[E] (⋀[E]^r (D_B E A hE))) →ₗ[B]
      (B ⊗[F] (⋀[F]^r V)) :=
    eV.symm.toLinearMap ∘ₗ exteriorPower.map r (alphaV E A hE) ∘ₗ eD.toLinearMap
  have heD : Function.Bijective eD := eD.bijective
  let aEquiv : (B ⊗[E] D_B E A hE) ≃ₗ[B] (B ⊗[F] V) :=
    LinearEquiv.ofBijective (alphaV E A hE) hadm
  let aInvExt := exteriorPower.map r aEquiv.symm.toLinearMap
  have hmap : Function.Bijective (exteriorPower.map r (alphaV E A hE)) := by
    constructor
    · apply Function.LeftInverse.injective (g := aInvExt)
      intro x
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
      have hleft : aEquiv.symm.toLinearMap ∘ₗ (alphaV E A hE) = LinearMap.id := by
        apply LinearMap.ext
        intro z
        exact aEquiv.symm_apply_apply z
      rw [hleft, exteriorPower.map_id, LinearMap.id_apply]
    · apply Function.RightInverse.surjective (g := aInvExt)
      intro x
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
      have hright : (alphaV E A hE) ∘ₗ aEquiv.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        exact aEquiv.apply_symm_apply z
      rw [hright, exteriorPower.map_id, LinearMap.id_apply]
  have heV : Function.Bijective eV.symm := eV.symm.bijective
  have hf : Function.Bijective f := by
    change Function.Bijective (eV.symm.toLinearMap ∘ₗ
      exteriorPower.map r (alphaV E A hE) ∘ₗ eD.toLinearMap)
    exact heV.comp (hmap.comp heD)
  have hf_surj : ∀ z : B ⊗[F] (⋀[F]^r V),
      ∃ x : B ⊗[E] (⋀[E]^r (D_B E A hE)), f x = z := hf.2
  have hsubinj : Function.Injective
      (LinearMap.baseChange B (⋀[F]^r V).subtype) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (⋀[F]^r V).injective_subtype
  have hfac : (alphaV E Ar hE) ∘ₗ (LinearMap.baseChange B extMap) = f := by
    apply (β.exteriorPower r).baseChange B |>.ext
    intro s
    rw [Module.Basis.baseChange_apply]
    apply hsubinj
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, alphaV_tmul, one_smul]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rw [hextMap]
    change _ = LinearMap.baseChange B (⋀[F]^r V).subtype
      (eV.symm (exteriorPower.map r (alphaV E A hE)
        (eD (1 ⊗ₜ[E] exteriorPower.ιMulti E r _))))
    rw [NT0139Powers.exteriorBaseChangeEquiv_ιMulti]
    rw [exteriorPower.map_apply_ιMulti]
    simp only [Function.comp_apply, alphaV_tmul, one_smul]
    have halpha : (fun j => alphaV E A hE
        (1 ⊗ₜ[E] β ((Set.powersetCard.ofFinEmbEquiv.symm s) j))) =
        (fun j => (β ((Set.powersetCard.ofFinEmbEquiv.symm s) j) : B ⊗[F] V)) := by
      funext j
      simp
    change _ = LinearMap.baseChange B (⋀[F]^r V).subtype
      (eV.symm (exteriorPower.ιMulti B r
        (fun j => alphaV E A hE
          (1 ⊗ₜ[E] β ((Set.powersetCard.ofFinEmbEquiv.symm s) j)))))
    rw [halpha]
    dsimp only [eV]
    change (List.ofFn fun j =>
        LinearMap.baseChange B (ExteriorAlgebra.ι F : V →ₗ[F] ExteriorAlgebra F V)
          ((β ((Set.powersetCard.ofFinEmbEquiv.symm s) j) : B ⊗[F] V))).prod =
      LinearMap.baseChange B (⋀[F]^r V).subtype
        ((NT0139Powers.exteriorBaseChangeEquiv (A := B) γ r).symm
          (exteriorPower.ιMulti B r (fun j =>
            (β ((Set.powersetCard.ofFinEmbEquiv.symm s) j) : B ⊗[F] V))))
    exact (NT0139Powers.exteriorBaseChangeEquiv_inverse_ιMulti
      (A := B) γ r (fun j =>
        (β ((Set.powersetCard.ofFinEmbEquiv.symm s) j) : B ⊗[F] V))).symm
  have ha_inj : Function.Injective (alphaV E Ar hE) :=
    alphaV_injective hE hreg Ar
  have hmapB_inj : Function.Injective (LinearMap.baseChange B extMap) := by
    intro x y hxy
    apply hf.1
    rw [← hfac]
    exact congrArg (alphaV E Ar hE) hxy
  have ha_surj : Function.Surjective (alphaV E Ar hE) := by
    intro y
    obtain ⟨x, hx⟩ := hf_surj y
    exact ⟨LinearMap.baseChange B extMap x, by simpa [← hfac] using hx⟩
  have ha : Function.Bijective (alphaV E Ar hE) := ⟨ha_inj, ha_surj⟩
  set_option maxHeartbeats 600000 in
  have hmapB_surj : Function.Surjective (LinearMap.baseChange B extMap) := by
    clear heD hmap heV hmapB_inj
    intro y
    let ay : B ⊗[F] (⋀[F]^r V) := alphaV E Ar hE y
    obtain ⟨x, hx⟩ := hf_surj ay
    refine ⟨x, ha.1 ?_⟩
    have hcomp := LinearMap.congr_fun hfac x
    simp only [LinearMap.comp_apply] at hcomp
    change alphaV E Ar hE (LinearMap.baseChange B extMap x) = ay
    exact hcomp.trans hx
  have hext_inj : Function.Injective extMap := by
    exact (Module.FaithfullyFlat.lTensor_injective_iff_injective E B extMap).mp (by
      simpa only [LinearMap.baseChange_eq_ltensor] using hmapB_inj)
  have hext_surj : Function.Surjective extMap := by
    exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E B extMap).mp (by
      simpa only [LinearMap.baseChange_eq_ltensor] using hmapB_surj)
  exact ⟨ha, hext_inj, hext_surj⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- [Thm 5.2.1(3), symmetric powers] If `V` is `B`-admissible and `r ≥ 1`, then `Sym^r V`
is `B`-admissible and the natural map `Sym^r(D_B(V)) → D_B(Sym^r V)` is an isomorphism.

**Model (documented fallback).** Mathlib has no quotient symmetric power, so `Sym^r` is
modelled by the submodule `symTensors` of symmetric tensors in the `r`-fold tensor power
(isomorphic to the book's `Sym^r` in characteristic zero, which covers every application
in the book).  Concretely:
* the carrier `Vsr` comes with a `G`-equivariant pinned isomorphism `jV` onto
  `symTensors F V r` (equivariance `hjV` relative to the tensor-power action, itself
  pinned on pure tensors by `hsmulTP`);
* `Sym^r(D_B(V))` is `symTensors E (D_B E A hE) r`;
* the natural map is carried as `σMap` and pinned (`hσ`) through `Θ`, the natural map of
  the full tensor powers, itself pinned (`hΘ`) on pure tensors via the canonical
  `B`-multilinear multiplication map `Φ` with
  `Φ (b₁ ⊗ v₁, …, b_r ⊗ v_r) = (b₁⋯b_r) ⊗ (v₁ ⊗ ⋯ ⊗ v_r)` (`hΦ`).  All of `Φ`, `Θ`,
  `σMap` are uniquely determined by these equations, so nothing is a free parameter.
  Dimension-only pinning is not used anywhere. -/
theorem thm_5_2_1_iii_sympow (r : ℕ) (hr : 1 ≤ r)
    {Vsr : Type*} [AddCommGroup Vsr] [Module F Vsr] [Module.Finite F Vsr]
    [DistribMulAction G Vsr] [DistribMulAction G (⨂[F]^r V)]
    (hsmulTP : ∀ (g : G) (v : Fin r → V),
      g • (PiTensorProduct.tprod F v) = PiTensorProduct.tprod F (fun j => g • v j))
    (jV : Vsr ≃ₗ[F] symTensors F V r)
    (hjV : ∀ (g : G) (x : Vsr), ((jV (g • x) : ⨂[F]^r V)) = g • ((jV x : ⨂[F]^r V)))
    (hE : ∀ (g : G) (e : E), g • (algebraMap E B e) = algebraMap E B e)
    (hreg : FGRegular F G B E C)
    (A : DiagAction F G B V) (Asr : DiagAction F G B Vsr)
    (hadm : Function.Bijective (alphaV E A hE))
    (Φ : MultilinearMap B (fun _ : Fin r => B ⊗[F] V) (B ⊗[F] (⨂[F]^r V)))
    (hΦ : ∀ (b : Fin r → B) (v : Fin r → V),
      Φ (fun j => b j ⊗ₜ[F] v j) = (∏ j, b j) ⊗ₜ[F] (PiTensorProduct.tprod F v))
    (Θ : (⨂[E]^r (D_B E A hE)) →ₗ[E] (B ⊗[F] (⨂[F]^r V)))
    (hΘ : ∀ d : Fin r → D_B E A hE,
      Θ (PiTensorProduct.tprod E d) = Φ (fun j => (d j : B ⊗[F] V)))
    (σMap : symTensors E (D_B E A hE) r →ₗ[E] D_B E Asr hE)
    (hσ : ∀ s : symTensors E (D_B E A hE) r,
      LinearMap.baseChange B ((symTensors F V r).subtype ∘ₗ jV.toLinearMap)
          ((σMap s : B ⊗[F] Vsr)) =
        Θ (s : ⨂[E]^r (D_B E A hE))) :
    Function.Bijective (alphaV E Asr hE) ∧ Function.Bijective σMap := by
  classical
  letI : Module.Free E B := Module.Free.of_divisionRing E B
  letI : Module.FaithfullyFlat E B := inferInstance
  letI : Module.Finite E (D_B E A hE) :=
    (invariants_finite_and_finrank_le hE hreg A).1
  let β := Module.finBasis E (D_B E A hE)
  let γ := Module.finBasis F V
  let eα : B ⊗[E] D_B E A hE ≃ₗ[B] B ⊗[F] V :=
    LinearEquiv.ofBijective (alphaV E A hE) hadm
  let eTP : (⨂[B]^r (B ⊗[E] D_B E A hE)) ≃ₗ[B]
      (⨂[B]^r (B ⊗[F] V)) :=
    LinearEquiv.ofBijective (PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap))
      (NT0139PowersGeneral.piTensor_map_bijective (fun _ : Fin r => eα))
  let q : B ⊗[E] (⨂[E]^r (D_B E A hE)) ≃ₗ[B]
      B ⊗[F] (⨂[F]^r V) :=
    (NT0139PowersGeneral.piTensorBaseChangeEquiv β r).trans
      (eTP.trans (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm)
  let Φlin : (⨂[B]^r (B ⊗[F] V)) →ₗ[B] B ⊗[F] (⨂[F]^r V) :=
    PiTensorProduct.lift Φ
  have hΦlin : Φlin = (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm.toLinearMap := by
    apply (Basis.piTensorProduct (fun _ : Fin r => γ.baseChange B)).ext
    intro p
    rw [Basis.piTensorProduct_apply]
    change PiTensorProduct.lift Φ (PiTensorProduct.tprod B
      (fun j => (γ.baseChange B) (p j))) = _
    rw [PiTensorProduct.lift.tprod]
    change Φ (fun j => (γ.baseChange B) (p j)) = _
    simp only [Module.Basis.baseChange_apply]
    rw [hΦ (fun _ => 1) (fun j => γ (p j))]
    simp only [Finset.prod_const_one]
    let e := NT0139PowersGeneral.piTensorBaseChangeEquiv (A := B) γ r
    have he : e (1 ⊗ₜ[F] PiTensorProduct.tprod F (fun j => γ (p j))) =
        PiTensorProduct.tprod B (fun j => 1 ⊗ₜ[F] γ (p j)) :=
      NT0139PowersGeneral.piTensorBaseChangeEquiv_tprod γ r _
    rw [← he]
    exact (e.symm_apply_apply _).symm
  let qE : (⨂[E]^r (D_B E A hE)) →ₗ[E] B ⊗[F] (⨂[F]^r V) :=
    q.toLinearMap.restrictScalars E ∘ₗ
      (TensorProduct.mk E B (⨂[E]^r (D_B E A hE))) 1
  have hqmap : qE = Θ := by
    apply NT0139PowersGeneral.piTensor_linearMap_ext
    intro d
    change q (1 ⊗ₜ[E] PiTensorProduct.tprod E d) = _
    simp only [q, LinearEquiv.trans_apply]
    rw [NT0139PowersGeneral.piTensorBaseChangeEquiv_tprod]
    change (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm
      (eTP (PiTensorProduct.tprod B (fun i => 1 ⊗ₜ[E] d i))) = _
    change (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm
      (PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap)
        (PiTensorProduct.tprod B (fun i => 1 ⊗ₜ[E] d i))) = _
    rw [PiTensorProduct.map_tprod]
    change (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm
      (PiTensorProduct.tprod B (fun i => alphaV E A hE (1 ⊗ₜ[E] d i))) = _
    simp only [alphaV_tmul, one_smul]
    change (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm
      (PiTensorProduct.tprod B (fun i => (d i : B ⊗[F] V))) = _
    change (NT0139PowersGeneral.piTensorBaseChangeEquiv γ r).symm.toLinearMap
      (PiTensorProduct.tprod B (fun i => (d i : B ⊗[F] V))) = _
    rw [← hΦlin, PiTensorProduct.lift.tprod, hΘ]
  have hq (x : ⨂[E]^r (D_B E A hE)) : q (1 ⊗ₜ[E] x) = Θ x := by
    exact LinearMap.congr_fun hqmap x
  set_option maxHeartbeats 800000 in
  set_option maxRecDepth 4000 in
  have hΘinj : Function.Injective Θ := by
    intro x y hxy
    apply (Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := B)
      (M := (⨂[E]^r (D_B E A hE))))
    apply q.injective
    calc
      q (1 ⊗ₜ[E] x) = Θ x := hq x
      _ = Θ y := hxy
      _ = q (1 ⊗ₜ[E] y) := (hq y).symm
  have hσinj : Function.Injective σMap := by
    intro x y hxy
    apply Subtype.ext
    apply hΘinj
    calc
      Θ (x : ⨂[E]^r (D_B E A hE)) =
          LinearMap.baseChange B ((symTensors F V r).subtype ∘ₗ jV.toLinearMap)
            ((σMap x : D_B E Asr hE) : B ⊗[F] Vsr) := (hσ x).symm
      _ = LinearMap.baseChange B ((symTensors F V r).subtype ∘ₗ jV.toLinearMap)
            ((σMap y : D_B E Asr hE) : B ⊗[F] Vsr) := by rw [hxy]
      _ = Θ (y : ⨂[E]^r (D_B E A hE)) := hσ y
  have hkerE : LinearMap.ker
      (NT0139PowersGeneral.symDefect E (D_B E A hE) r) =
      symTensors E (D_B E A hE) r := by
    ext x
    simp only [LinearMap.mem_ker, NT0139PowersGeneral.symDefect_apply, symTensors,
      Submodule.mem_mk]
    constructor
    · intro hx σ
      have h := congrFun hx σ
      exact sub_eq_zero.mp h
    · intro hx
      funext σ
      exact sub_eq_zero.mpr (hx σ)
  let eBC_D : B ⊗[E] symTensors E (D_B E A hE) r ≃ₗ[B]
      LinearMap.ker (NT0139PowersGeneral.symDefect B (B ⊗[E] D_B E A hE) r) :=
    (LinearEquiv.baseChange E B _ _
      (LinearEquiv.ofEq _ _ hkerE.symm)).trans
      (NT0139PowersGeneral.symFixedBaseChangeEquiv β r)
  let eSymTP : LinearMap.ker
      (NT0139PowersGeneral.symDefect B (B ⊗[E] D_B E A hE) r) ≃ₗ[B]
      LinearMap.ker (NT0139PowersGeneral.symDefect B (B ⊗[F] V) r) :=
    { toFun := fun x => ⟨eTP x, funext fun σ => by
        change PiTensorProduct.reindex B (fun _ => B ⊗[F] V) σ (eTP x) - eTP x = 0
        change PiTensorProduct.reindex B (fun _ => B ⊗[F] V) σ
            (PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap) x) - eTP x = 0
        rw [← PiTensorProduct.map_reindex]
        have hx := congrFun x.property σ
        change PiTensorProduct.reindex B (fun _ => B ⊗[E] D_B E A hE) σ x - x = 0 at hx
        rw [sub_eq_zero.mp hx]
        change eTP x - eTP x = 0
        exact sub_self _
      ⟩
      invFun := fun y => ⟨eTP.symm y, funext fun σ => by
        change PiTensorProduct.reindex B (fun _ => B ⊗[E] D_B E A hE) σ
          (eTP.symm y) - eTP.symm y = 0
        rw [sub_eq_zero]
        apply eTP.injective
        change PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap)
            (PiTensorProduct.reindex B (fun _ => B ⊗[E] D_B E A hE) σ
              (eTP.symm y)) = eTP (eTP.symm y)
        change eTP (PiTensorProduct.reindex B
          (fun _ => B ⊗[E] D_B E A hE) σ (eTP.symm y)) = eTP (eTP.symm y)
        rw [show eTP (PiTensorProduct.reindex B
          (fun _ => B ⊗[E] D_B E A hE) σ (eTP.symm y)) =
          PiTensorProduct.reindex B (fun _ => B ⊗[F] V) σ y by
            change PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap)
              (PiTensorProduct.reindex B (fun _ => B ⊗[E] D_B E A hE) σ
                (eTP.symm y)) = _
            calc
              _ = PiTensorProduct.reindex B (fun _ => B ⊗[F] V) σ
                    (PiTensorProduct.map (fun _ : Fin r => eα.toLinearMap) (eTP.symm y)) :=
                  PiTensorProduct.map_reindex
                    (fun _ : Fin r => eα.toLinearMap) σ (eTP.symm y)
              _ = _ := by rw [show PiTensorProduct.map
                (fun _ : Fin r => eα.toLinearMap) (eTP.symm y) = y by
                  exact eTP.apply_symm_apply y]]
        rw [eTP.apply_symm_apply]
        have hy := congrFun y.property σ
        change PiTensorProduct.reindex B (fun _ => B ⊗[F] V) σ y - y = 0 at hy
        exact sub_eq_zero.mp hy
      ⟩
      left_inv := fun x => Subtype.ext (eTP.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (eTP.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (eTP.map_add x y)
      map_smul' := fun c x => Subtype.ext (eTP.map_smul c x) }
  have hkerF : LinearMap.ker (NT0139PowersGeneral.symDefect F V r) =
      symTensors F V r := by
    ext x
    simp only [LinearMap.mem_ker, NT0139PowersGeneral.symDefect_apply, symTensors,
      Submodule.mem_mk]
    constructor
    · intro hx σ
      exact sub_eq_zero.mp (congrFun hx σ)
    · intro hx
      funext σ
      exact sub_eq_zero.mpr (hx σ)
  let eBC_V : B ⊗[F] symTensors F V r ≃ₗ[B]
      LinearMap.ker (NT0139PowersGeneral.symDefect B (B ⊗[F] V) r) :=
    (LinearEquiv.baseChange F B _ _
      (LinearEquiv.ofEq _ _ hkerF.symm)).trans
      (NT0139PowersGeneral.symFixedBaseChangeEquiv γ r)
  letI : AddCommGroup (symTensors E (D_B E A hE) r) :=
    Module.addCommMonoidToAddCommGroup E
  letI : AddCommGroup (symTensors F V r) :=
    Module.addCommMonoidToAddCommGroup F
  letI : Module.Free E (symTensors E (D_B E A hE) r) :=
    Module.Free.of_divisionRing E (symTensors E (D_B E A hE) r)
  letI : Module.Free F (symTensors F V r) :=
    Module.Free.of_divisionRing F (symTensors F V r)
  have hdimSym : Module.finrank E (symTensors E (D_B E A hE) r) =
      Module.finrank F (symTensors F V r) := by
    calc
      _ = Module.finrank B (B ⊗[E] symTensors E (D_B E A hE) r) :=
        (Module.finrank_baseChange (R := B) (S := E)
          (M' := symTensors E (D_B E A hE) r)).symm
      _ = Module.finrank B (LinearMap.ker (NT0139PowersGeneral.symDefect B (B ⊗[E] D_B E A hE) r)) := eBC_D.finrank_eq
      _ = Module.finrank B (LinearMap.ker (NT0139PowersGeneral.symDefect B (B ⊗[F] V) r)) := eSymTP.finrank_eq
      _ = Module.finrank B (B ⊗[F] symTensors F V r) := eBC_V.finrank_eq.symm
      _ = _ := Module.finrank_baseChange (R := B) (S := F)
        (M' := symTensors F V r)
  have hdimVsr : Module.finrank F Vsr = Module.finrank F (symTensors F V r) :=
    jV.finrank_eq
  letI : Module.Finite E (D_B E Asr hE) :=
    (invariants_finite_and_finrank_le hE hreg Asr).1
  have hdimD_le : Module.finrank E (D_B E Asr hE) ≤ Module.finrank F Vsr :=
    (thm_5_2_1_i hE hreg Asr).2.2.1
  have hdimDom_le : Module.finrank E (symTensors E (D_B E A hE) r) ≤
      Module.finrank E (D_B E Asr hE) :=
    LinearMap.finrank_le_finrank_of_injective hσinj
  have hdimEq : Module.finrank E (D_B E Asr hE) = Module.finrank F Vsr := by
    omega
  have hσsurj : Function.Surjective σMap := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hσinj]
    omega
  exact ⟨(thm_5_2_1_i hE hreg Asr).2.2.2.mp hdimEq, hσinj, hσsurj⟩
end BrinonConrad_5_2_1

end Admissible

end PAdicHodge.Section05

end BrinonConrad_Thm_5_2_1
