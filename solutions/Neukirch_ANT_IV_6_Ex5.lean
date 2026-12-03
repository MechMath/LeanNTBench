/- @problem
id:          NT-0307
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/317
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex5



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex5

namespace ProofSupport
open scoped BigOperators
variable {K B C : Type*} [Group K] [CommGroup B] [CommGroup C]
theorem transfer_map (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (ψ : B →* C) :
    ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer (ψ.comp φ) := by
  classical
  ext g
  let T : H.LeftTransversal := default
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def φ T g,
    MonoidHom.transfer_def (ψ.comp φ) T g]
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

/-- Transfer evaluated using any chosen representative of each left coset. -/
theorem transfer_eq_prod_representatives (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H,
        φ ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
          have hq : QuotientGroup.mk (f q) = q := hf q
          have hq' : QuotientGroup.mk (f (g⁻¹ • q)) = g⁻¹ • q := hf _
          have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
              QuotientGroup.mk (g * f (g⁻¹ • q)) := by
            calc
              QuotientGroup.mk (f q) = q := hq
              _ = g • (g⁻¹ • q) := by simp
              _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hq']
              _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
                rw [MulAction.Quotient.smul_mk, smul_eq_mul]
          simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩ := by
  classical
  let T : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [MonoidHom.transfer_def φ T g]
  unfold Subgroup.leftTransversals.diff
  apply Finset.prod_congr rfl
  intro q _
  have hrep (r : K ⧸ H) : (T.2.leftQuotientEquiv r : K) = f r :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf r
  have hvalue :
      ((T.2.leftQuotientEquiv q : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv q : K)) =
        (f q)⁻¹ * g * f (g⁻¹ • q) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [hrep, smul_eq_mul]
    group
  congr 1
  apply Subtype.ext
  exact hvalue


noncomputable def towerActionElement (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) : H :=
  ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
    have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
        QuotientGroup.mk (g * f (g⁻¹ • q)) := by
      calc
        QuotientGroup.mk (f q) = q := hf q
        _ = g • (g⁻¹ • q) := by simp
        _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hf _]
        _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩

@[simp] theorem towerActionElement_coe (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) :
    (towerActionElement H f hf g q : K) =
      (f q)⁻¹ * g * f (g⁻¹ • q) := rfl

/-- The representative product formula in terms of the subgroup element
determined by the action on a coset. -/
theorem transfer_eq_prod_towerActionElement (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (towerActionElement H f hf g q) :=
  transfer_eq_prod_representatives H φ f hf g


def quotientEquivMap {L : Type*} [Group L] (e : K ≃* L) (H : Subgroup K) :
    K ⧸ H ≃ L ⧸ H.map e.toMonoidHom :=
  Quotient.congr e.toEquiv (by
    intro a b
    dsimp
    rw [← Quotient.eq'', ← Quotient.eq'', QuotientGroup.eq, QuotientGroup.eq,
      ← map_inv, ← map_mul]
    constructor
    · intro hab
      exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact e.injective heq ▸ hx)

theorem quotientEquivMap_mk {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (a : K) :
    quotientEquivMap e H (QuotientGroup.mk a) = QuotientGroup.mk (e a) := rfl

theorem quotientEquivMap_smul {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (g : K) (p : K ⧸ H) :
    quotientEquivMap e H (g • p) = e g • quotientEquivMap e H p := by
  induction p using Quotient.inductionOn with | h a =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientEquivMap_mk, map_mul,
      quotientEquivMap_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Representatives transported by a group equivalence remain representatives. -/
theorem quotientEquivMap_representatives {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk) :
    Function.RightInverse
      (fun q : L ⧸ H.map e.toMonoidHom =>
        e (f ((quotientEquivMap e H).symm q))) QuotientGroup.mk := by
  intro q
  have h := congrArg (quotientEquivMap e H)
    (hf ((quotientEquivMap e H).symm q))
  rw [quotientEquivMap_mk, Equiv.apply_symm_apply] at h
  exact h

/-- A transfer factor is preserved by transporting the subgroup and its
cosets along a group equivalence. -/
theorem towerActionElement_equiv {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (p : K ⧸ H) :
    (e.subgroupMap H) (towerActionElement H f hf g p) =
      towerActionElement (H.map e.toMonoidHom)
        (fun q : L ⧸ H.map e.toMonoidHom =>
          e (f ((quotientEquivMap e H).symm q)))
        (quotientEquivMap_representatives e H f hf)
        (e g) (quotientEquivMap e H p) := by
  apply Subtype.ext
  have hact : (quotientEquivMap e H).symm ((e g)⁻¹ • quotientEquivMap e H p) =
      g⁻¹ • p := by
    rw [← map_inv, ← quotientEquivMap_smul, Equiv.symm_apply_apply]
  simp only [MulEquiv.coe_subgroupMap_apply, towerActionElement_coe,
    Equiv.symm_apply_apply, hact, map_mul, map_inv]

/-- Transfer is natural under a group equivalence of the ambient groups. -/
theorem transfer_equiv {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) [H.FiniteIndex] [(H.map e.toMonoidHom).FiniteIndex]
    (φ : H.map e.toMonoidHom →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) := by
  classical
  ext g
  let E := quotientEquivMap e H
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let fL : L ⧸ H.map e.toMonoidHom → L :=
    fun q => e (f (E.symm q))
  have hfL : Function.RightInverse fL QuotientGroup.mk :=
    quotientEquivMap_representatives e H f hf
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (L ⧸ H.map e.toMonoidHom) :=
    (H.map e.toMonoidHom).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ (e g) =
    MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) g
  rw [transfer_eq_prod_towerActionElement (H.map e.toMonoidHom) φ fL hfL (e g),
    transfer_eq_prod_towerActionElement H
      (φ.comp (e.subgroupMap H).toMonoidHom) f hf g]
  calc
    ∏ q : L ⧸ H.map e.toMonoidHom,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) q) =
      ∏ p : K ⧸ H,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) (E p)) := by
          exact (E.prod_comp _).symm
    _ = ∏ p : K ⧸ H,
        (φ.comp (e.subgroupMap H).toMonoidHom)
          (towerActionElement H f hf g p) := by
          apply Finset.prod_congr rfl
          intro p _
          exact congrArg φ (towerActionElement_equiv e H f hf g p).symm


theorem transfer_subgroup_congr {H H' : Subgroup K} (h : H = H')
    [H.FiniteIndex] [H'.FiniteIndex] (φ : H' →* B) :
    MonoidHom.transfer (φ.comp (MulEquiv.subgroupCongr h).toMonoidHom) =
      MonoidHom.transfer φ := by
  cases h
  rfl


noncomputable def topAbelianizationMap {H K : Type*} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup H] [IsTopologicalGroup K]
    (f : H →* K) (hf : Continuous f) :
    TopologicalAbelianization H →* TopologicalAbelianization K := by
  apply QuotientGroup.map (commutator H).topologicalClosure
    (commutator K).topologicalClosure f
  apply Subgroup.topologicalClosure_minimal
  · intro x hx
    have hmap : f x ∈ (commutator H).map f := ⟨x, hx, rfl⟩
    have hle : (commutator H).map f ≤ commutator K := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact Subgroup.le_topologicalClosure _ (hle hmap)
  · exact (Subgroup.isClosed_topologicalClosure _).preimage hf



noncomputable def subgroupConjugation (H : Subgroup K)
    (hn : ∀ s : K, ∀ x ∈ H, s * x * s⁻¹ ∈ H) (s : K) : H →* H where
  toFun x := ⟨s * x * s⁻¹, hn s x x.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

theorem transfer_conjugate (H : Subgroup K) [H.FiniteIndex]
    (hn : ∀ s : K, ∀ x ∈ H, s * x * s⁻¹ ∈ H) (s : K) (φ : H →* B) :
    MonoidHom.transfer (φ.comp (subgroupConjugation H hn s)) =
      MonoidHom.transfer φ := by
  let e : K ≃* K := MulAut.conj s
  have hm : H.map e.toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hn s y hy
    · intro hx
      refine ⟨s⁻¹ * x * s, ?_, ?_⟩
      · simpa using hn s⁻¹ x hx
      · change s * (s⁻¹ * x * s) * s⁻¹ = x
        group
  letI : (H.map e.toMonoidHom).FiniteIndex := hm.symm ▸ inferInstance
  let φ' := φ.comp (MulEquiv.subgroupCongr hm).toMonoidHom
  have ht : MonoidHom.transfer φ' = MonoidHom.transfer φ := transfer_subgroup_congr hm φ
  have he : φ'.comp (e.subgroupMap H).toMonoidHom =
      φ.comp (subgroupConjugation H hn s) := by ext x; rfl
  have h := transfer_equiv e H φ'
  rw [he, ht] at h
  rw [← h]
  ext x
  change MonoidHom.transfer φ (s * x * s⁻¹) = MonoidHom.transfer φ x
  simp

end ProofSupport


variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The transfer (Verlagerung) `Ver : G_K → G_L^{ab}` for `V = G_L ≤ U = G_K`
of finite index: Mathlib's `MonoidHom.transfer` composed into the topological
abelianization `G_L^{ab} = G_L / cl[G_L, G_L]` (the profinite abelianization,
as appropriate for closed subgroups of a profinite group).  Since the target
is abelian, it factors through `G_K^{ab}`; the exercise's `Ver` is the induced
map on `G_K^{ab}`. -/
noncomputable def VerHom (U V : Subgroup G) (h : V ≤ U) [(V.subgroupOf U).FiniteIndex] :
    ↥U →* TopologicalAbelianization ↥V :=
  MonoidHom.transfer ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
    (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- `y ∈ G_L^{ab}` is fixed by conjugation with `σ`: for every representative
`τ ∈ G_L` of `y` with `στσ⁻¹ ∈ G_L`, the class of `στσ⁻¹` is again `y`.
(Quantifying over representatives avoids constructing the conjugation
automorphism of the quotient.) -/
def ConjFixed (V : Subgroup G) (σ : G) (y : TopologicalAbelianization ↥V) : Prop :=
  ∀ τ : ↥V, (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = y →
    ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) = y

/-- **Neukirch IV.§6, Exercise 5** (book p. 306).

"If `L|K` is a finite Galois extension, then `G_L^{ab}` is a `G(L|K)`-module
in a canonical way, and the transfer from `G_K` to `G_L` is a homomorphism
`Ver : G_K^{ab} → (G_L^{ab})^{G(L|K)}`."

Encoding.  `U = G_K ⊇ V = G_L` closed subgroups (`K` an arbitrary field of
the theory), `V` normal in `U` (`hGal`) of finite index (instance binder).
`G_L^{ab}` is the topological abelianization.  The three clauses:
(1) conjugation by any `σ ∈ G_K` descends to a well-defined map on
`G_L^{ab}`; (2) `V = G_L` acts trivially — together (1) and (2) are the
"canonical `G(L|K)`-module structure"; (3) every transfer value
`Ver(x) ∈ G_L^{ab}` is `G(L|K)`-invariant, i.e. `Ver` maps into
`(G_L^{ab})^{G(L|K)}` (that `Ver` factors through `G_K^{ab}` is automatic
since the target is abelian). -/
theorem statement
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V : Subgroup G) (hU : IsClosed (U : Set G)) (hV : IsClosed (V : Set G))
    (hVU : V ≤ U) (hGal : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    [(V.subgroupOf U).FiniteIndex] :
    -- (1) conjugation descends to G_L^{ab}
    (∀ σ ∈ U, ∀ τ τ' : ↥V,
      (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = QuotientGroup.mk τ' →
      ∀ (h : σ * ↑τ * σ⁻¹ ∈ V) (h' : σ * ↑τ' * σ⁻¹ ∈ V),
        (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) =
          QuotientGroup.mk (⟨σ * ↑τ' * σ⁻¹, h'⟩ : ↥V)) ∧
    -- (2) inner conjugation (by G_L) is trivial on G_L^{ab}: the action is a
    --     G(L|K) = U/V action
    (∀ σ ∈ V, ∀ τ : ↥V, ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) =
        QuotientGroup.mk τ) ∧
    -- (3) the transfer lands in the G(L|K)-invariants
    (∀ x : ↥U, ∀ σ ∈ U, ConjFixed G V σ (VerHom G U V hVU x)) := by
  let H := V.subgroupOf U
  have hn : ∀ s : U, ∀ x ∈ H, s * x * s⁻¹ ∈ H := by
    intro s x hx
    exact hGal s s.property x hx
  let c (s : U) : V →* V :=
    { toFun := fun x => ⟨(s : G) * x * (s : G)⁻¹, hGal s s.property x x.property⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp }
  have hc (s : U) : Continuous (c s) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  let ψ (s : U) := ProofSupport.topAbelianizationMap (c s) (hc s)
  let φ : H →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  have ht (s : U) : (ψ s).comp (MonoidHom.transfer φ) = MonoidHom.transfer φ := by
    rw [ProofSupport.transfer_map]
    have he : (ψ s).comp φ = φ.comp (ProofSupport.subgroupConjugation H hn s) := by
      ext x
      rfl
    rw [he, ProofSupport.transfer_conjugate H hn s φ]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x y hxy hx hy
    exact congrArg (ψ ⟨s, hs⟩) hxy
  · intro s hs x hx
    change (QuotientGroup.mk' ((commutator V).topologicalClosure))
      ((⟨s, hs⟩ : V) * x * (⟨s, hs⟩ : V)⁻¹) = _
    simp
  · intro x s hs τ hτ hconj
    change ψ ⟨s, hs⟩ (QuotientGroup.mk τ) = VerHom G U V hVU x
    rw [hτ]
    exact DFunLike.congr_fun (ht ⟨s, hs⟩) x

end IV_6_ex5

end Sec6A

end Neukirch_ANT_IV_6_Ex5
