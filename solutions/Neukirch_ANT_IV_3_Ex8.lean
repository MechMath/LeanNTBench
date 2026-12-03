/- @problem
id:          NT-0288
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex8
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/298
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Filter Topology

namespace Neukirch_ANT_IV_3_Ex7




namespace Sec3

namespace IV_3_ex7

/-- **Neukirch IV.§3, Exercise 7** (p. 284).
"Even for infinite Galois extensions `L|K`, one has Hilbert's theorem 90:
`H¹(G(L|K), L*) = 1`."

Here `H¹` is the continuous cohomology of Exercise 4: `G(L|K)` carries the Krull
topology (Mathlib's `krullTopology` instance on `L ≃ₐ[K] L`) and `L*` the discrete
topology, so the claim is: every *continuous* (= locally constant) 1-cocycle
`f : G(L|K) → L*` — left convention `f(στ) = f(σ) · σ(f(τ))` — is a 1-coboundary
`f(σ) = σ(b)/b` for some `b ∈ L*`.  No finiteness of `L|K` is assumed. -/
theorem statement (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → Lˣ)
    (hf_cont : IsLocallyConstant f)
    (hf_cocycle : ∀ σ τ : L ≃ₐ[K] L, (f (σ * τ) : L) = f σ * σ (f τ)) :
    ∃ b : Lˣ, ∀ σ : L ≃ₐ[K] L, (f σ : L) = σ (b : L) / (b : L) := by
  classical
  have h1 : f 1 = 1 := by
    apply Units.ext
    have h := hf_cocycle 1 1
    simp only [one_mul, AlgEquiv.one_apply] at h
    exact (mul_right_cancel₀ (Units.ne_zero (f 1)) (by simpa using h)).symm
  have hnhds : {σ | f σ = 1} ∈ nhds (1 : L ≃ₐ[K] L) := by
    simpa only [h1] using hf_cont.eventually_eq 1
  obtain ⟨E, hEfin, hEnorm, hEfix⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K L _).mp hnhds
  letI : FiniteDimensional K E := hEfin
  letI : Normal K E := hEnorm
  let r : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  have hker : ∀ σ, r σ = 1 → f σ = 1 := by
    intro σ hσ
    apply hEfix
    change σ ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := congrArg (fun g : E ≃ₐ[K] E => (g ⟨x, hx⟩ : L)) hσ
    exact (AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩).symm.trans h
  have hsame : ∀ σ τ, r σ = r τ → f σ = f τ := by
    intro σ τ heq
    have hk : f (σ⁻¹ * τ) = 1 := hker _ (by simp [map_mul, heq])
    apply Units.ext
    have h := hf_cocycle σ (σ⁻¹ * τ)
    simpa [hk] using h.symm
  have hmem : ∀ σ, (f σ : L) ∈ E := by
    intro σ
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,
      IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have ht : r τ = 1 := by
      ext x
      exact (AlgEquiv.restrictNormal_commutes τ E x).trans (hτ x)
    have heq := hsame (τ * σ) σ (by simp [map_mul, ht])
    have h := hf_cocycle τ σ
    simpa [heq, hker τ ht] using h.symm
  let lift : (E ≃ₐ[K] E) → (L ≃ₐ[K] L) := Function.surjInv hr
  have hlift : ∀ g, r (lift g) = g := Function.surjInv_eq hr
  let fE : (E ≃ₐ[K] E) → Eˣ := fun g =>
    Units.mk0 ⟨(f (lift g) : L), hmem (lift g)⟩ (by
      intro h
      exact Units.ne_zero (f (lift g)) (congrArg Subtype.val h))
  have hfE : ∀ σ, ((fE (r σ) : E) : L) = (f σ : L) := by
    intro σ
    exact congrArg Units.val (hsame (lift (r σ)) σ (hlift (r σ)))
  have hcE : groupCohomology.IsMulCocycle₁ fE := by
    intro g h
    obtain ⟨σ, rfl⟩ := hr g
    obtain ⟨τ, rfl⟩ := hr h
    apply Units.ext
    apply Subtype.val_injective
    change ((fE (r σ * r τ) : E) : L) =
      (((r σ) (fE (r τ) : E) : E) : L) * ((fE (r σ) : E) : L)
    rw [← map_mul, hfE]
    rw [show (((r σ) (fE (r τ) : E) : E) : L) =
      σ ((fE (r τ) : E) : L) from AlgEquiv.restrictNormal_commutes σ E _]
    rw [hfE, hfE, hf_cocycle, mul_comm]
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units fE hcE
  let bL : Lˣ := Units.map E.val.toMonoidHom b
  refine ⟨bL, fun σ => ?_⟩
  have h := congrArg (fun u : Eˣ => ((u : E) : L)) (hb (r σ))
  simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_coe, hfE] at h
  change (((r σ) (b : E) : E) : L) / ((b : E) : L) = (f σ : L) at h
  rw [show (((r σ) (b : E) : E) : L) = σ ((b : E) : L) from
    AlgEquiv.restrictNormal_commutes σ E (b : E)] at h
  exact h.symm

end IV_3_ex7

end Sec3

end Neukirch_ANT_IV_3_Ex7



namespace Neukirch_ANT_IV_3_Ex8


set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000


namespace Sec3

namespace IV_3_ex8

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `Z¹(G,A)`: continuous (locally constant) 1-cocycles, left convention
`f(στ) = f(σ) · σ(f(τ))`.  (Duplicate of `IV_3_ex4.Z1`.) -/
def Z1 : Subgroup (G → A) where
  carrier := {f | IsLocallyConstant f ∧ ∀ σ τ : G, f (σ * τ) = f σ * σ • f τ}
  one_mem' := ⟨IsLocallyConstant.const 1, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.mul hg, fun σ τ => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf' σ τ, hg' σ τ, smul_mul']
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨hf.inv, fun σ τ => ?_⟩
    rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, hf' σ τ, mul_inv, smul_inv']

/-- `B¹(G,A)`: 1-coboundaries `f_a(σ) = σ(a)/a`, `a ∈ A`. -/
def B1 : Subgroup (G → A) where
  carrier := {f | ∃ a : A, ∀ σ : G, f σ = σ • a / a}
  one_mem' := ⟨1, fun σ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun σ => by
      rw [Pi.mul_apply, ha σ, hb σ, div_mul_div_comm, smul_mul']⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    refine ⟨a⁻¹, fun σ => ?_⟩
    simp only [Pi.inv_apply, ha σ, smul_inv', div_eq_mul_inv, mul_inv, inv_inv,
      mul_comm]

/-- `H¹(G,A) = Z¹(G,A)/B¹(G,A)`. -/
abbrev H1 : Type _ := Z1 G A ⧸ (B1 G A).subgroupOf (Z1 G A)

variable (n : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  [IsSepClosure K Kbar]

/-- The natural action of the absolute Galois group `G_K = G(K̄|K)` on the group
`μ_n ⊆ K̄*` of `n`-th roots of unity, `σ • ζ = σ(ζ)` (via
`restrictRootsOfUnity`). -/
instance galSMul : SMul (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) :=
  ⟨fun σ ζ => restrictRootsOfUnity σ n ζ⟩

omit [IsSepClosure K Kbar] in
@[simp] lemma galSMul_coe (σ : Kbar ≃ₐ[K] Kbar) (ζ : rootsOfUnity n Kbar) :
    (((σ • ζ : rootsOfUnity n Kbar) : Kbarˣ) : Kbar) = σ ((ζ : Kbarˣ) : Kbar) :=
  restrictRootsOfUnity_coe_apply σ ζ

/-- `μ_n` is a (continuous, multiplicative) `G_K`-module: the Galois action on the
roots of unity distributes over multiplication. -/
instance : MulDistribMulAction (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) where
  smul := (· • ·)
  one_smul ζ := Subtype.ext (Units.ext (by simp))
  mul_smul σ τ ζ := Subtype.ext (Units.ext (by simp [AlgEquiv.mul_apply]))
  smul_mul σ ζ ξ := Subtype.ext (Units.ext (by simp))
  smul_one σ := Subtype.ext (Units.ext (by simp))

open scoped Pointwise

private lemma locallyConstant_galois_eval (x : Kbar) :
    IsLocallyConstant (fun σ : Kbar ≃ₐ[K] Kbar => σ x) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  refine ⟨σ • (MulAction.stabilizer (Kbar ≃ₐ[K] Kbar) x : Set (Kbar ≃ₐ[K] Kbar)),
    (stabilizer_isOpen_of_isIntegral x).leftCoset σ,
    ⟨1, Subgroup.one_mem _, mul_one σ⟩, ?_⟩
  rintro τ ⟨g, hg, rfl⟩
  change σ (g x) = σ x
  exact congrArg σ hg

private def RootData
    (f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) (a : Kˣ) : Prop :=
  ∃ α : Kbarˣ, (α : Kbar) ^ n = algebraMap K Kbar (a : K) ∧
    ∀ σ : Kbar ≃ₐ[K] Kbar,
      (((f : (Kbar ≃ₐ[K] Kbar) → rootsOfUnity n Kbar) σ : Kbarˣ) : Kbar) =
        σ (α : Kbar) / (α : Kbar)

private lemma exists_rootData
    (f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) :
    ∃ a : Kˣ, RootData n K Kbar f a := by
  classical
  let f₀ : (Kbar ≃ₐ[K] Kbar) → Kbarˣ := fun σ => (f.1 σ : Kbarˣ)
  have hc : IsLocallyConstant f₀ := f.2.1.comp Subtype.val
  have hmul : ∀ σ τ, (f₀ (σ * τ) : Kbar) = f₀ σ * σ (f₀ τ) := by
    intro σ τ
    have h := congrArg (fun z : rootsOfUnity n Kbar => ((z : Kbarˣ) : Kbar)) (f.2.2 σ τ)
    simpa [f₀, galSMul_coe] using h
  obtain ⟨α, hα⟩ := Neukirch_ANT_IV_3_Ex7.Sec3.IV_3_ex7.statement K Kbar f₀ hc hmul
  have hfixed : ∀ σ : Kbar ≃ₐ[K] Kbar, σ ((α : Kbar) ^ n) = (α : Kbar) ^ n := by
    intro σ
    have hpow : ((f₀ σ : Kbar) ^ n) = 1 := by
      have h := (f.1 σ).2
      exact congrArg Units.val h
    rw [hα σ, div_pow, div_eq_one_iff_eq (pow_ne_zero _ α.ne_zero)] at hpow
    simpa using hpow
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (K := Kbar)
    ((α : Kbar) ^ n)).mpr hfixed
  have ha0 : a ≠ 0 := by
    intro h
    have := ha
    rw [h, map_zero] at this
    exact pow_ne_zero n α.ne_zero this.symm
  exact ⟨Units.mk0 a ha0, α, ha.symm, hα⟩

omit [IsSepClosure K Kbar] in
private lemma rootData_mul
    {f g : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)} {a b : Kˣ}
    (ha : RootData n K Kbar f a) (hb : RootData n K Kbar g b) :
    RootData n K Kbar (f * g) (a * b) := by
  obtain ⟨α, hα, hf⟩ := ha
  obtain ⟨β, hβ, hg⟩ := hb
  refine ⟨α * β, ?_, ?_⟩
  · simp [mul_pow, hα, hβ]
  · intro σ
    change ((f.1 σ : Kbarˣ) : Kbar) * ((g.1 σ : Kbarˣ) : Kbar) = _
    rw [hf, hg]
    simp [map_mul, div_mul_div_comm]

omit [IsSepClosure K Kbar] in
private lemma rootData_one :
    RootData n K Kbar (1 : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) 1 := by
  exact ⟨1, by simp, fun σ => by simp⟩

private lemma rootData_class_unique
    {f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)} {a b : Kˣ}
    (ha : RootData n K Kbar f a) (hb : RootData n K Kbar f b) :
    (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.mk b := by
  obtain ⟨α, hα, hf⟩ := ha
  obtain ⟨β, hβ, hg⟩ := hb
  have hfixed : ∀ σ : Kbar ≃ₐ[K] Kbar,
      σ ((α : Kbar) / (β : Kbar)) = (α : Kbar) / (β : Kbar) := by
    intro σ
    have he := (hf σ).symm.trans (hg σ)
    rw [map_div₀]
    apply (div_eq_div_iff ((map_ne_zero σ).mpr β.ne_zero) β.ne_zero).mpr
    have hx := (div_eq_div_iff α.ne_zero β.ne_zero).mp he
    simpa [mul_comm] using hx
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (K := Kbar)
    ((α : Kbar) / (β : Kbar))).mpr hfixed
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hc
    exact div_ne_zero α.ne_zero β.ne_zero hc.symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨Units.mk0 c hc0, ?_⟩
  apply Units.ext
  apply (algebraMap K Kbar).injective
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
    Units.val_div_eq_div_val, map_pow, map_div₀]
  rw [hc, div_pow, hα, hβ]

private lemma rootData_exists_for_unit (hn : ¬ (ringChar K ∣ n)) (a : Kˣ) :
    ∃ f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar), RootData n K Kbar f a := by
  classical
  have hnK : (n : K) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff K (ringChar K) n).mp h)
  have hnL : (n : Kbar) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K Kbar)).mpr hnK
  letI : NeZero (n : Kbar) := ⟨hnL⟩
  letI : IsSepClosed Kbar := IsSepClosure.sep_closed K
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K Kbar (a : K)) n
  have hα0 : α ≠ 0 := by
    intro hz
    have hn0 : n ≠ 0 := by intro hnz; simp [hnz] at hnK
    rw [hz, zero_pow hn0] at hα
    exact (map_ne_zero (algebraMap K Kbar)).mpr a.ne_zero hα.symm
  let αu : Kbarˣ := Units.mk0 α hα0
  let fval : (Kbar ≃ₐ[K] Kbar) → Kbarˣ := fun σ =>
    Units.map σ.toRingEquiv.toMonoidHom αu / αu
  have hpow : ∀ σ, fval σ ∈ rootsOfUnity n Kbar := by
    intro σ
    change (fval σ) ^ n = 1
    apply Units.ext
    simp only [fval, αu, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
      Units.coe_map, Units.val_mk0, Units.val_one]
    change (σ α / α) ^ n = 1
    rw [div_pow, ← map_pow, hα, σ.commutes, div_self]
    exact (map_ne_zero (algebraMap K Kbar)).mpr a.ne_zero
  let fv : (Kbar ≃ₐ[K] Kbar) → rootsOfUnity n Kbar := fun σ => ⟨fval σ, hpow σ⟩
  have hfv : ∀ σ, ((fv σ : Kbarˣ) : Kbar) = σ α / α := by
    intro σ
    simp [fv, fval, αu]
  have hfcont : IsLocallyConstant fv := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(locallyConstant_galois_eval K Kbar α).eventually_eq σ] with τ hτ
    apply Subtype.ext
    apply Units.ext
    rw [hfv, hfv, hτ]
  have hfcoc : ∀ σ τ, fv (σ * τ) = fv σ * σ • fv τ := by
    intro σ τ
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, galSMul_coe, hfv, AlgEquiv.mul_apply]
    rw [map_div₀]
    field_simp [hα0, (map_ne_zero σ).mpr hα0]
  let f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) := ⟨fv, hfcont, hfcoc⟩
  exact ⟨f, αu, hα, hfv⟩

private lemma rootData_coboundary_iff
    {f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)} {a : Kˣ}
    (ha : RootData n K Kbar f a) :
    f ∈ (B1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)).subgroupOf
      (Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) ↔
    (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = 1 := by
  constructor
  · rintro ⟨ζ, hζ⟩
    have hdata : RootData n K Kbar f 1 := by
      refine ⟨ζ.1, ?_, ?_⟩
      · simpa using congrArg Units.val ζ.2
      · intro σ
        have h := congrArg (fun z : rootsOfUnity n Kbar => ((z : Kbarˣ) : Kbar)) (hζ σ)
        simpa [galSMul_coe] using h
    exact rootData_class_unique n K Kbar ha hdata
  · intro heq
    obtain ⟨c, hc⟩ := QuotientGroup.eq_one_iff a |>.mp heq
    obtain ⟨α, hα, hf⟩ := ha
    let cu : Kbarˣ := Units.map (algebraMap K Kbar).toMonoidHom c
    let ζu : Kbarˣ := α / cu
    have hζpow : ζu ^ n = 1 := by
      apply Units.ext
      simp only [ζu, cu, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
        Units.coe_map, Units.val_one]
      rw [div_pow, hα, ← map_pow]
      have hc' : (c : K) ^ n = (a : K) := congrArg Units.val hc
      rw [hc']
      change algebraMap K Kbar (a : K) / algebraMap K Kbar (a : K) = 1
      exact div_self ((map_ne_zero (algebraMap K Kbar)).mpr a.ne_zero)
    let ζ : rootsOfUnity n Kbar := ⟨ζu, hζpow⟩
    refine ⟨ζ, fun σ => ?_⟩
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_div, Units.val_div_eq_div_val, galSMul_coe]
    change ((f.1 σ : Kbarˣ) : Kbar) = _
    simp only [ζ, ζu, cu, Units.val_div_eq_div_val, Units.coe_map]
    change ((f.1 σ : Kbarˣ) : Kbar) =
      σ ((α : Kbar) / algebraMap K Kbar (c : K)) /
        ((α : Kbar) / algebraMap K Kbar (c : K))
    rw [hf, map_div₀, σ.commutes]
    field_simp [α.ne_zero, (map_ne_zero (algebraMap K Kbar)).mpr c.ne_zero]

/-- **Neukirch IV.§3, Exercise 8** (p. 284).
"If `n` is not divisible by the characteristic of the field `K` and if `μ_n` denotes
the group of `n`-th roots of unity in the separable closure `K̄`, then
`H¹(G_K, μ_n) ≅ K*/K*ⁿ`."

Encoding: `G_K = K̄ ≃ₐ[K] K̄` carries the Krull topology, `μ_n = rootsOfUnity n K̄`
carries the Galois action above, and `H¹` is the continuous cohomology of
Exercise 4.  `K*/K*ⁿ` is `Kˣ` modulo the range of the `n`-th-power map.  The
isomorphism is pinned to be the canonical (Kummer) one: the class of `a ∈ K*`
corresponds to the class of the cocycle `σ ↦ σ(α)/α`, where `α ∈ K̄*` is any `n`-th
root of `a`.  The hypothesis `char K ∤ n` is `¬ (ringChar K ∣ n)` (in characteristic
zero, `ringChar K = 0`, this says exactly `n ≠ 0`). -/
theorem statement (hn : ¬ (ringChar K ∣ n)) :
    ∃ e : H1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) ≃*
          Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range,
      ∀ (f : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) (a : Kˣ) (α : Kbarˣ),
        (α : Kbar) ^ n = algebraMap K Kbar (a : K) →
        (∀ σ : Kbar ≃ₐ[K] Kbar,
          ((((f : (Kbar ≃ₐ[K] Kbar) → (rootsOfUnity n Kbar)) σ : Kbarˣ)) : Kbar)
            = σ (α : Kbar) / (α : Kbar)) →
        e (QuotientGroup.mk f) = QuotientGroup.mk a := by
  classical
  let a : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) → Kˣ :=
    fun f => Classical.choose (exists_rootData n K Kbar f)
  have ha : ∀ f, RootData n K Kbar f (a f) := fun f =>
    Classical.choose_spec (exists_rootData n K Kbar f)
  let χ : Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar) →*
      Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range :=
    { toFun := fun f => QuotientGroup.mk (a f)
      map_one' := rootData_class_unique n K Kbar (ha 1) (rootData_one n K Kbar)
      map_mul' := fun f g =>
        rootData_class_unique n K Kbar (ha (f * g))
          (rootData_mul n K Kbar (ha f) (ha g)) }
  have hχ : Function.Surjective χ := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨f, hf⟩ := rootData_exists_for_unit n K Kbar hn b
    exact ⟨f, rootData_class_unique n K Kbar (ha f) hf⟩
  have hker : (B1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)).subgroupOf
      (Z1 (Kbar ≃ₐ[K] Kbar) (rootsOfUnity n Kbar)) = χ.ker := by
    ext f
    exact rootData_coboundary_iff n K Kbar (ha f)
  let e := QuotientGroup.liftEquiv _ hχ hker
  refine ⟨e, ?_⟩
  intro f b α hα hf
  exact rootData_class_unique n K Kbar (ha f) ⟨α, hα, hf⟩

end IV_3_ex8

end Sec3

end Neukirch_ANT_IV_3_Ex8
