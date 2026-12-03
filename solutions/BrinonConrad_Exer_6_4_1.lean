/- @problem
id:          NT-0122
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.6.4.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Exer_6_4_1.lean
status:      in-review
targets:     exer_6_4_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/131
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_6_4_1


namespace PAdicHodge.Section06

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

/-- [def:6.2.x] A *filtered vector space* over a field `F` (an object of `Fil_F`, building on
Definition 4.1.1): a finite-dimensional `F`-vector space `D` with a decreasing `ℤ`-indexed
filtration by subspaces that is *exhaustive* (`Fil^i = D` for `i ≪ 0`) and *separated*
(`Fil^i = 0` for `i ≫ 0`). In the finite-dimensional setting these two finite conditions are
equivalent to `⨆ᵢ Fil^i = ⊤` and `⨅ᵢ Fil^i = ⊥`, and we record the latter sup/inf forms. -/
structure FilteredVectorSpace (F : Type*) [Field F]
    (D : Type*) [AddCommGroup D] [Module F D] [Module.Finite F D] where
  /-- the filtration `Fil^i(D)`. -/
  Fil : ℤ → Submodule F D
  /-- decreasing: `Fil^{i+1} ⊆ Fil^i`. -/
  decreasing : ∀ i : ℤ, Fil (i + 1) ≤ Fil i
  /-- exhaustive: `Fil^i = D` for sufficiently negative `i`. -/
  exhaustive : ∃ a : ℤ, ∀ i : ℤ, i ≤ a → Fil i = ⊤
  /-- separated: `Fil^i = 0` for sufficiently positive `i`. -/
  separated : ∃ b : ℤ, ∀ i : ℤ, b ≤ i → Fil i = ⊥

/-- [def:6.2.2] The *tensor product* `D ⊗ D'` in `Fil_F`: underlying space `D ⊗_F D'`, with
filtration `Fil^n(D ⊗ D') = ∑_{p+q=n} Fil^p(D) ⊗_F Fil^q(D')`. We define this filtration as
the supremum over pairs `(p,q)` with `p + q = n` of the images of `Fil^p D ⊗ Fil^q D'`. -/
noncomputable def tensorFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    ℤ → Submodule F (D ⊗[F] D') :=
  fun n => ⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
    LinearMap.range
      (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2))

/-- [def:6.2.2] The tensor product filtration is exhaustive and separated, so `D ⊗ D'`
is again an object of `Fil_F`. We package it as a `FilteredVectorSpace`. -/
noncomputable def def_6_2_2_tensor {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    FilteredVectorSpace F (D ⊗[F] D') where
  Fil := tensorFil FD FD'
  decreasing := by
    intro i
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i + 1)⟩
    -- map the summand `(p, q)` with `p+q=i+1` to the summand `(p, q-1)` with `p+(q-1)=i`
    have hmono :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil q))
          ≤ LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil (q - 1))) := by
      refine TensorProduct.range_mapIncl_mono le_rfl ?_
      have := FD'.decreasing (q - 1)
      simpa using this
    refine le_trans hmono ?_
    refine le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
      LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
      ⟨(p, q - 1), by omega⟩
  exhaustive := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    obtain ⟨aD', haD'⟩ := FD'.exhaustive
    refine ⟨aD + aD', ?_⟩
    intro i hi
    refine top_le_iff.mp ?_
    -- the single summand `(aD, i - aD)` is already `⊤`
    have hsum :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD)))
          ≤ tensorFil FD FD' i :=
      le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
        LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
        ⟨(aD, i - aD), by omega⟩
    have hFD : FD.Fil aD = ⊤ := haD aD le_rfl
    have hFD' : FD'.Fil (i - aD) = ⊤ := haD' (i - aD) (by omega)
    have htop :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD))) = ⊤ := by
      rw [hFD, hFD', TensorProduct.range_mapIncl,
        TensorProduct.map₂_mk_top_top_eq_top]
    rw [htop] at hsum
    exact hsum
  separated := by
    obtain ⟨bD, hbD⟩ := FD.separated
    obtain ⟨bD', hbD'⟩ := FD'.separated
    refine ⟨bD + bD', ?_⟩
    intro i hi
    refine le_bot_iff.mp ?_
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i)⟩
    -- since `p + q = i ≥ bD + bD'`, either `p ≥ bD` or `q ≥ bD'`
    rcases le_or_gt bD p with hp | hp
    · have : FD.Fil p = ⊥ := hbD p hp
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_left]
    · have hq : bD' ≤ q := by omega
      have : FD'.Fil q = ⊥ := hbD' q hq
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_right]

/-- [def:6.2.2] The *dual* `D^∨` of `D ∈ Fil_F`: underlying space `Hom_F(D, F)` with
`Fil^i(D^∨) = (Fil^{1-i} D)^⊥ = {ℓ | Fil^{1-i}(D) ⊆ ker ℓ}`. The shift `1 - i` (rather than
`-i`) ensures `F[0]^∨ = F[0]`. -/
noncomputable def dualFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) :
    FilteredVectorSpace F (Module.Dual F D) where
  Fil := fun i => (FD.Fil (1 - i)).dualAnnihilator
  decreasing := by
    intro i
    -- `1 - (i+1) ≤ 1 - i`, so `FD.Fil (1-(i+1)) ≤ FD.Fil (1-i)`; `dualAnnihilator` is antitone
    apply Submodule.dualAnnihilator_anti
    have := FD.decreasing (1 - (i + 1))
    have h : (1 : ℤ) - (i + 1) + 1 = 1 - i := by ring
    rw [h] at this
    exact this
  exhaustive := by
    obtain ⟨bD, hbD⟩ := FD.separated
    refine ⟨1 - bD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊥ := hbD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_bot]
  separated := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    refine ⟨1 - aD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊤ := haD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_top]

section Helpers
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]
private noncomputable def homEquiv : W ⊗[F] Module.Dual F V ≃ₗ[F] (V →ₗ[F] W) :=
  (TensorProduct.comm F W (Module.Dual F V)) ≪≫ₗ dualTensorHomEquiv F V W
private theorem homEquiv_tmul (w : W) (l : Module.Dual F V) (v : V) :
    homEquiv (w ⊗ₜ[F] l) v=l v • w := rfl
private def homFil (FV : FilteredVectorSpace F V) (FW : FilteredVectorSpace F W) (i : ℤ) :
    Submodule F (V →ₗ[F] W) where
  carrier := {T | ∀ j, (FV.Fil j).map T ≤ FW.Fil (j+i)}
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU j y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact (FW.Fil (j+i)).add_mem (hT j ⟨x,hx,rfl⟩) (hU j ⟨x,hx,rfl⟩)
  smul_mem' := by
    intro c T hT j y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact (FW.Fil (j+i)).smul_mem c (hT j ⟨x,hx,rfl⟩)
private theorem tensor_le_hom (FV : FilteredVectorSpace F V) (FW : FilteredVectorSpace F W) (i : ℤ) :
    (tensorFil FW (dualFil FV) i).map (homEquiv (F:=F) (V:=V) (W:=W)).toLinearMap ≤ homFil FV FW i := by
  rw [tensorFil,Submodule.map_iSup]
  apply iSup_le
  rintro ⟨⟨p,q⟩,hpq⟩
  rw [Submodule.map_le_iff_le_comap,TensorProduct.range_mapIncl]
  apply Submodule.map₂_le.mpr
  intro w hw l hl
  change ∀ j,(FV.Fil j).map (homEquiv (w ⊗ₜ[F] l)) ≤ FW.Fil (j+i)
  intro j y hy
  obtain ⟨v,hv,rfl⟩ := hy
  rw [homEquiv_tmul]
  by_cases h : j+i ≤ p
  · exact (FW.Fil (j+i)).smul_mem _ ((antitone_int_of_succ_le FW.decreasing) h hw)
  · have hj : 1-q ≤ j := by omega
    have hv' := (antitone_int_of_succ_le FV.decreasing) hj hv
    have hz := (Submodule.mem_dualAnnihilator l).mp hl v hv'
    rw [hz,zero_smul]
    exact (FW.Fil (j+i)).zero_mem
private noncomputable def proj (S : Submodule F V) : V →ₗ[F] V :=
  S.subtype.comp (S.linearProjOfIsCompl (Classical.choose S.exists_isCompl) (Classical.choose_spec S.exists_isCompl))
private theorem proj_mem (S : Submodule F V) (v : V) : proj S v ∈ S := by
  exact (S.linearProjOfIsCompl _ _ v).2
private theorem proj_eq_self (S : Submodule F V) (v : V) (hv : v ∈ S) : proj S v=v := by
  exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left
    (Classical.choose_spec S.exists_isCompl) ⟨v,hv⟩)
private theorem proj_top : proj (⊤ : Submodule F V)=LinearMap.id := by
  ext v
  exact proj_eq_self ⊤ v trivial
private theorem proj_bot : proj (⊥ : Submodule F V)=0 := by
  ext v
  exact proj_mem ⊥ v
private theorem projected_map_mem
    (FV : FilteredVectorSpace F V) (FW : FilteredVectorSpace F W) (i j : ℤ)
    (T : V →ₗ[F] W) (hT : T ∈ homFil FV FW i) :
    T.comp (proj (FV.Fil j)-proj (FV.Fil (j+1))) ∈
      (tensorFil FW (dualFil FV) i).map (homEquiv (F:=F) (V:=V) (W:=W)).toLinearMap := by
  classical
  let S := FV.Fil j
  let b := Module.finBasis F S
  let Q := proj (FV.Fil j)-proj (FV.Fil (j+1))
  have hQ (v : V) : Q v ∈ S := by
    exact S.sub_mem (proj_mem S v)
      (FV.decreasing j (proj_mem (FV.Fil (j+1)) v))
  let q : V →ₗ[F] S := Q.codRestrict S hQ
  let ell (a) : Module.Dual F V := (b.coord a).comp q
  let w (a) : W := T (b a)
  have hw a : w a ∈ FW.Fil (j+i) := hT j ⟨b a,(b a).2,rfl⟩
  have hell a : ell a ∈ (FV.Fil (j+1)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    have hq : q v=0 := by
      apply Subtype.ext
      change proj (FV.Fil j) v-proj (FV.Fil (j+1)) v=0
      rw [proj_eq_self _ _ (FV.decreasing j hv),proj_eq_self _ _ hv,sub_self]
    simp [ell,hq]
  let z : W ⊗[F] Module.Dual F V := ∑ a, w a ⊗ₜ[F] ell a
  have hz : z ∈ tensorFil FW (dualFil FV) i := by
    apply Submodule.sum_mem
    intro a ha
    apply (le_iSup (fun pq : {pq : ℤ×ℤ // pq.1+pq.2=i} =>
      LinearMap.range (TensorProduct.mapIncl (FW.Fil pq.1.1) ((dualFil FV).Fil pq.1.2)))
      ⟨(j+i,-j),by omega⟩)
    refine ⟨(⟨w a,hw a⟩ ⊗ₜ[F] ⟨ell a,?_⟩),?_⟩
    · simpa [dualFil,add_comm] using hell a
    · rfl
  refine ⟨z,hz,?_⟩
  ext v
  change homEquiv z v=T (Q v)
  dsimp [z]
  simp only [map_sum,LinearMap.sum_apply,homEquiv_tmul]
  have heq := congrArg (T.comp S.subtype) (b.sum_repr (q v))
  simpa only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply,ell,w,q,
    Module.Basis.coord_apply,LinearMap.codRestrict_apply] using heq

private theorem hom_le_tensor (FV : FilteredVectorSpace F V) (FW : FilteredVectorSpace F W) (i : ℤ) :
    homFil FV FW i ≤
      (tensorFil FW (dualFil FV) i).map (homEquiv (F:=F) (V:=V) (W:=W)).toLinearMap := by
  classical
  intro T hT
  obtain ⟨a,ha⟩ := FV.exhaustive
  obtain ⟨b,hb⟩ := FV.separated
  let N := (max b a-a).toNat
  have hN : a+(N:ℤ)=max b a := by dsimp [N]; omega
  let P (m : ℕ) : V →ₗ[F] V := proj (FV.Fil (a+m))
  have hP0 : P 0=LinearMap.id := by dsimp [P]; rw [add_zero,ha a le_rfl,proj_top]
  have hPN : P N=0 := by dsimp [P]; rw [hN,hb _ (le_max_left _ _),proj_bot]
  have hsum : ∑ m ∈ Finset.range N,(P m-P (m+1))=LinearMap.id := by
    have h := Finset.sum_range_sub' P N
    simpa [hP0,hPN] using h
  have hTsum : T=∑ m ∈ Finset.range N,T.comp (P m-P (m+1)) := by
    ext v
    have h := congrArg (fun Q : V →ₗ[F] V => T (Q v)) hsum
    simpa only [LinearMap.sum_apply,map_sum,LinearMap.comp_apply,LinearMap.id_apply] using h.symm
  rw [hTsum]
  apply Submodule.sum_mem
  intro m hm
  convert projected_map_mem FV FW i (a+m) T hT using 1
  dsimp [P]
  push_cast
  congr 3 <;> ring

end Helpers

section BrinonConrad_6_4_1
/-- [exer:6.4.1] The naturally induced filtration on `Hom_F(D', D)` for `D, D' ∈ Fil_F` can be
described in two equivalent ways. The *ad hoc* definition uses `D ⊗_F D'^∨ ≃ Hom_F(D', D)` with
the tensor/dual filtrations; the direct description is
`Fil^i(Hom_F(D', D)) = {T | ∀ j, T(Fil^j D') ⊆ Fil^{j+i} D}`. We assert these two filtrations
agree: transporting the tensor-of-(D, D'^∨) filtration along the canonical isomorphism
`D ⊗_F D'^∨ ≃ Hom_F(D', D)` yields exactly the explicit Hom-filtration. The canonical
isomorphism is Mathlib's `dualTensorHomEquiv F D' D : D'^∨ ⊗_F D ≃ Hom_F(D', D)`, bridged via
`TensorProduct.comm` to the `D ⊗_F D'^∨` order; on pure tensors it sends `d ⊗ ℓ ↦ (x ↦ ℓ(x)·d)`.

Equivalently `Fil^i(Hom_F(D', D)) = Hom_{Fil_F}(D', D[i])` for all `i ∈ ℤ`. -/
theorem exer_6_4_1 {F : Type*} [Field F]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD' : FilteredVectorSpace F D') (FD : FilteredVectorSpace F D) :
    ∀ i : ℤ,
      (((def_6_2_2_tensor FD (dualFil FD')).Fil i).map
          ((TensorProduct.comm F D (Module.Dual F D')) ≪≫ₗ
            (dualTensorHomEquiv F D' D)).toLinearMap : Set (D' →ₗ[F] D))
        = { T : D' →ₗ[F] D | ∀ j : ℤ, (FD'.Fil j).map T ≤ FD.Fil (j + i) } := by
  intro i
  have heq := le_antisymm (tensor_le_hom FD' FD i) (hom_le_tensor FD' FD i)
  exact congrArg (fun S : Submodule F (D' →ₗ[F] D) => (S : Set (D' →ₗ[F] D))) heq

end BrinonConrad_6_4_1

end PAdicHodge.Section06

end BrinonConrad_Exer_6_4_1
