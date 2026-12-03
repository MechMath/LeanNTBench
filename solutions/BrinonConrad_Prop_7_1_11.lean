/- @problem
id:          NT-0150
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.7.1.11
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_7_1_11.lean
status:      staging
targets:     prop_7_1_11
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/160
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section07

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

section BrinonConrad_7_1_11

@[implicit_reducible] private def coinducedAction (GK : Type*) [Group GK] (U : Subgroup GK) (n : ℕ) :
    DistribMulAction GK ((GK ⧸ U) → ZMod n) where
  toMulAction := arrowAction
  smul_zero g := rfl
  smul_add g f h := rfl

private abbrev Coinduced (GK : Type*) [Group GK] (U : Subgroup GK) (n : ℕ) :=
  (GK ⧸ U) → ZMod n

private instance (GK : Type*) [Group GK] (U : Subgroup GK) (n : ℕ) :
    DistribMulAction GK (Coinduced GK U n) := coinducedAction GK U n

private theorem actionKernel_finiteIndex (GK : Type*) [Group GK]
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction GK M] :
    (MulAction.toPermHom GK M).ker.FiniteIndex := by
  infer_instance

private theorem easyDirections (GK : Type*) [Group GK] (I : Subgroup GK)
    (M : Type*) [AddCommGroup M] [DistribMulAction GK M]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (hunramFiber : ∀ (X : FinEtO) (g : GK), g ∈ I → ∀ x : fiberPts X, g • x = x)
    (Realizes : FinEtO → Prop)
    (hRealizes : ∀ X, Realizes X ↔ Nonempty { e : fiberPts X ≃+ M //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x }) :
    ((∃ X, Realizes X) → (∀ g ∈ I, ∀ m : M, g • m = m)) ∧
    (∀ X Y, Realizes X → Realizes Y → Nonempty { e : fiberPts X ≃+ fiberPts Y //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x }) := by
  constructor
  · rintro ⟨X, hX⟩ g hg m
    obtain ⟨e, he⟩ := (hRealizes X).mp hX
    obtain ⟨x, rfl⟩ := e.surjective m
    rw [← he, hunramFiber X g hg]
  · intro X Y hX hY
    obtain ⟨eX, hXeq⟩ := (hRealizes X).mp hX
    obtain ⟨eY, hYeq⟩ := (hRealizes Y).mp hY
    refine ⟨⟨eX.trans eY.symm, ?_⟩⟩
    intro g x
    apply eY.injective
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rw [hXeq, hYeq]
    simp

private def HasFiber (GK : Type*) [Group GK] (FinEtO : Type*)
    (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (A : Type*) [AddCommGroup A] [DistribMulAction GK A] : Prop :=
  ∃ X : FinEtO, Nonempty { e : fiberPts X ≃+ A //
    ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x }

private theorem hasFiber_prod (GK : Type*) [Group GK]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (hprod : ∀ X Y : FinEtO, ∃ Z : FinEtO, Nonempty
        { e : fiberPts Z ≃+ fiberPts X × fiberPts Y //
          ∀ (g : GK) (z : fiberPts Z), e (g • z) = (g • (e z).1, g • (e z).2) })
    (A B : Type*) [AddCommGroup A] [DistribMulAction GK A]
    [AddCommGroup B] [DistribMulAction GK B]
    (hA : HasFiber GK FinEtO fiberPts A) (hB : HasFiber GK FinEtO fiberPts B) :
    HasFiber GK FinEtO fiberPts (A × B) := by
  obtain ⟨X, ⟨eX, heX⟩⟩ := hA
  obtain ⟨Y, ⟨eY, heY⟩⟩ := hB
  obtain ⟨Z, ⟨eZ, heZ⟩⟩ := hprod X Y
  refine ⟨Z, ⟨eZ.trans (eX.prodCongr eY), ?_⟩⟩
  intro g z
  change (eX (eZ (g • z)).1, eY (eZ (g • z)).2) =
    (g • eX (eZ z).1, g • eY (eZ z).2)
  rw [heZ]
  simp only [heX, heY]

private theorem hasFiber_equiv (GK : Type*) [Group GK]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (A B : Type*) [AddCommGroup A] [DistribMulAction GK A]
    [AddCommGroup B] [DistribMulAction GK B]
    (e : A ≃+ B) (he : ∀ (g : GK) (a : A), e (g • a) = g • e a)
    (hA : HasFiber GK FinEtO fiberPts A) :
    HasFiber GK FinEtO fiberPts B := by
  obtain ⟨X, ⟨eX, heX⟩⟩ := hA
  refine ⟨X, ⟨eX.trans e, ?_⟩⟩
  intro g x
  simp only [AddEquiv.trans_apply]
  rw [heX, he]

private theorem hasFiber_embedded (GK : Type*) [Group GK]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (hsub : ∀ (X : FinEtO) (S : AddSubgroup (fiberPts X)),
      (∀ (g : GK), ∀ x ∈ S, g • x ∈ S) → ∃ Y : FinEtO, Nonempty
        { e : fiberPts Y ≃+ S //
          ∀ (g : GK) (y : fiberPts Y), (e (g • y) : fiberPts X) = g • (e y : fiberPts X) })
    (A B : Type*) [AddCommGroup A] [DistribMulAction GK A]
    [AddCommGroup B] [DistribMulAction GK B]
    (f : A →+ B) (hf : Function.Injective f)
    (hf_eq : ∀ (g : GK) (a : A), f (g • a) = g • f a)
    (hB : HasFiber GK FinEtO fiberPts B) :
    HasFiber GK FinEtO fiberPts A := by
  obtain ⟨X, ⟨eB, heB⟩⟩ := hB
  let f' : A →+ fiberPts X := eB.symm.toAddMonoidHom.comp f
  have hf'_eq (g : GK) (a : A) : f' (g • a) = g • f' a := by
    apply eB.injective
    change eB (eB.symm (f (g • a))) = eB (g • eB.symm (f a))
    rw [eB.apply_symm_apply, hf_eq, heB, eB.apply_symm_apply]
  have hf' : Function.Injective f' := eB.symm.injective.comp hf
  let S := f'.range
  have hS : ∀ (g : GK), ∀ x ∈ S, g • x ∈ S := by
    rintro g x ⟨a, rfl⟩
    exact ⟨g • a, hf'_eq g a⟩
  obtain ⟨Y, ⟨eY, heY⟩⟩ := hsub X S hS
  let E : A ≃+ S := AddEquiv.ofBijective f'.rangeRestrict
    ⟨(fun _ _ h => hf' (congrArg Subtype.val h)), f'.rangeRestrict_surjective⟩
  refine ⟨Y, ⟨eY.trans E.symm, ?_⟩⟩
  intro g y
  apply hf'
  change f' (E.symm (eY (g • y))) = f' (g • E.symm (eY y))
  rw [hf'_eq]
  have hE (s : S) : f' (E.symm s) = (s : fiberPts X) := by
    change (E (E.symm s) : fiberPts X) = s
    rw [E.apply_symm_apply]
  rw [hE, hE, heY]

private theorem kernelData (GK : Type*) [Group GK] (I : Subgroup GK)
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction GK M]
    (hI : ∀ g ∈ I, ∀ m : M, g • m = m) :
    let U := (DistribMulAction.toAddAut GK M).ker
    I ≤ U ∧ U.Normal ∧ U.FiniteIndex := by
  dsimp
  let φ := DistribMulAction.toAddAut GK M
  constructor
  · intro g hg
    change φ g = 1
    apply AddEquiv.ext
    intro m
    exact hI g hg m
  constructor
  · infer_instance
  · infer_instance

private theorem coinducedEmbedding (GK : Type*) [Group GK]
    (M : Type*) [AddCommGroup M] [DistribMulAction GK M]
    (U : Subgroup GK) [U.Normal]
    (hU : U ≤ (DistribMulAction.toAddAut GK M).ker)
    (ι : Type*) (n : ι → ℕ) (e : M ≃+ ((i : ι) → ZMod (n i))) :
    letI : (i : ι) → DistribMulAction GK ((GK ⧸ U) → ZMod (n i)) :=
      fun i => coinducedAction GK U (n i)
    ∃ f : M →+ ((i : ι) → (GK ⧸ U) → ZMod (n i)),
      Function.Injective f ∧ ∀ (g : GK) (m : M), f (g • m) = g • f m := by
  letI : (i : ι) → DistribMulAction GK ((GK ⧸ U) → ZMod (n i)) :=
    fun i => coinducedAction GK U (n i)
  let F : (GK ⧸ U) →* AddAut M :=
    QuotientGroup.lift U (DistribMulAction.toAddAut GK M) hU
  let f : M →+ ((i : ι) → (GK ⧸ U) → ZMod (n i)) := {
    toFun := fun m i q => e (F q⁻¹ m) i
    map_zero' := by
      funext i q
      change e (F q⁻¹ (0 : M)) i = 0
      simp
    map_add' x y := by
      funext i q
      change e (F q⁻¹ (x + y)) i = e (F q⁻¹ x) i + e (F q⁻¹ y) i
      simp
  }
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    apply e.injective
    funext i
    have h := congrFun (congrFun hxy i) (1 : GK ⧸ U)
    simpa [f] using h
  · intro g m
    funext i q
    change e (F q⁻¹ (g • m)) i = e (F (g⁻¹ • q)⁻¹ m) i
    have hq : g⁻¹ • q = (g⁻¹ : GK ⧸ U) * q := by
      induction q using Quotient.inductionOn' with
      | _ a => simp [smul_eq_mul]
    rw [hq, mul_inv_rev, map_mul]
    simp only [map_inv, inv_inv]
    have hFg : F (g : GK ⧸ U) = DistribMulAction.toAddAut GK M g := rfl
    rw [hFg]
    rfl

private theorem factorCoprime (M : Type*) [AddCommGroup M] [Finite M]
    (p : ℕ) (hsize : ¬ p ∣ Nat.card M)
    (ι : Type*) [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i)
    (e : M ≃+ ((i : ι) → ZMod (n i))) :
    ∀ i, ¬ p ∣ n i := by
  classical
  letI (i : ι) : NeZero (n i) := ⟨(hn i).ne'⟩
  intro i hpi
  have hcard : Nat.card M = ∏ j, n j := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  apply hsize
  rw [hcard]
  exact dvd_trans hpi (by simpa using Finset.dvd_prod_of_mem n (Finset.mem_univ i))

private theorem hasFiber_pi (GK : Type*) [Group GK]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (hprod : ∀ X Y : FinEtO, ∃ Z : FinEtO, Nonempty
        { e : fiberPts Z ≃+ fiberPts X × fiberPts Y //
          ∀ (g : GK) (z : fiberPts Z), e (g • z) = (g • (e z).1, g • (e z).2) })
    (ι : Type*) [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, DistribMulAction GK (A i)]
    (hA : ∀ i, HasFiber GK FinEtO fiberPts (A i))
    (hzero : HasFiber GK FinEtO fiberPts PUnit) :
    HasFiber GK FinEtO fiberPts ((i : ι) → A i) := by
  classical
  cases nonempty_fintype ι
  revert A
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι
  · intro α β _ e h B _ _ hB
    exact hasFiber_equiv GK FinEtO fiberPts _ _
      (LinearEquiv.piCongrLeft ℤ B e).toAddEquiv
      (by
        intro g x
        funext i
        obtain ⟨j, rfl⟩ := e.surjective i
        change (Equiv.piCongrLeft' B e.symm).symm (g • x) (e.symm.symm j) =
          g • (Equiv.piCongrLeft' B e.symm).symm x (e.symm.symm j)
        simp only [Equiv.piCongrLeft'_symm_apply_apply, Pi.smul_apply]
        rfl)
      (h _ (fun i => hB _))
  · intro B _ _ hB
    exact hasFiber_equiv GK FinEtO fiberPts _ _
      (AddEquiv.ofUnique : PUnit ≃+ ((i : PEmpty) → B i))
      (by intro g x; exact Subsingleton.elim _ _) hzero
  · intro α _ h B _ _ hB
    exact hasFiber_equiv GK FinEtO fiberPts _ _
      (LinearEquiv.piOptionEquivProd ℤ).symm.toAddEquiv
      (by intro g x; funext i; cases i <;> rfl)
      (hasFiber_prod GK FinEtO fiberPts hprod _ _ (hB none)
        (h _ (fun i => hB (some i))))

private theorem hasFiber_unit (GK : Type*) [Group GK]
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (U : Subgroup GK) [U.Normal] [U.FiniteIndex]
    (hrich : ∀ n : ℕ, 0 < n → ∀ U : Subgroup GK, U.Normal →
      U.FiniteIndex → ∃ X : FinEtO, Nonempty
        { e : fiberPts X ≃+ ((GK ⧸ U) → ZMod n) //
          ∀ (g : GK) (x : fiberPts X) (q : GK ⧸ U), e (g • x) q = e x (g⁻¹ • q) }) :
    HasFiber GK FinEtO fiberPts PUnit := by
  obtain ⟨X, ⟨e, he⟩⟩ := hrich 1 (by omega) U inferInstance inferInstance
  haveI : Unique (Coinduced GK U 1) := inferInstance
  let e' : fiberPts X ≃+ PUnit := e.trans (AddEquiv.ofUnique : Coinduced GK U 1 ≃+ PUnit)
  refine ⟨X, ⟨e', ?_⟩⟩
  intro g x
  exact Subsingleton.elim _ _

/-- [prop:7.1.11] The functor `𝒳 ↦ 𝒳_K` from finite étale `𝒪_K`-schemes to finite étale
`K`-schemes is an equivalence onto the full subcategory of finite étale `K`-schemes `X` for
which `X(\overline K)` has *unramified* `G_K`-action.  In particular, a finite `G_K`-module of
size prime to `p` admits an integral model iff it is unramified, in which case the model is
finite étale and *unique*.

Modeling.  We encode the "in particular" statement for a finite `G_K`-module `M` of size prime
to `p`, with unramifiedness as "the inertia subgroup `I` acts trivially".  The category of
finite étale `𝒪_K`-(group) schemes is carried abstractly: a type `FinEtO` of objects with
geometric generic-fibre points `fiberPts X` (finite `G_K`-modules), subject to the facts the
book's proof uses about this category, none of which mentions `M`'s own action:
* `hunramFiber` — the fibre of a finite étale `𝒪_K`-scheme is unramified (`I` acts trivially);
* `hrich` — for every `n` prime to `p` and every open normal `U ⊇ I`, the category contains the
  coinduced object with fibre `(G_K/U) → ℤ/n` and precomposition action (the constant scheme
  `(ℤ/n)_{𝒪_{K'}}`, Weil-restricted from the unramified extension `𝒪_{K'} = 𝒪_K^{U}`);
* `hprod` — closure under products (fiber products over the base);
* `hsub` — closure under `G_K`-stable subgroups of fibres (clopen étale subgroup schemes).
`Realizes X` ("`X` is an integral model of `M`") is pinned by `hRealizes`: the fibre of `X` is
`M` as a `G_K`-module.

Conclusion: `M` admits an integral model **iff** `M` is unramified, and any two integral
models have `G_K`-equivariantly isomorphic fibres (uniqueness; on fibres, as full faithfulness
of the generic-fibre functor identifies models with their fibres).  The forward implication is
the easy direction (from `hunramFiber`); the reverse is the genuine content: an unramified `M`
is equivariantly embedded into the coinduced module `(G_K/U) → M` for `U` the (open, normal,
`⊇ I`) kernel of the action, which is realized via `hrich` + `hprod` after splitting the
coefficient group `M` into cyclic factors (sizes prime to `p` by `hsize`), and `M` itself is
then carved out by `hsub`.  Note that none of `hrich`/`hprod`/`hsub` individually instantiates
to the conclusion: the richness axioms never mention the given action of `G_K` on `M`.

Scope: the first paragraph (the full equivalence of categories onto unramified objects) is
encoded only through its module-theoretic consequences (`hunramFiber`, the iff, and fibre-level
uniqueness); uniqueness of the model as a *scheme* is stated at the level of fibres. -/
theorem prop_7_1_11 (GK : Type*) [Group GK] (I : Subgroup GK)
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction GK M]
    (p : ℕ) (hp : p.Prime) (hsize : ¬ (p ∣ Nat.card M))
    (FinEtO : Type*) (fiberPts : FinEtO → Type*)
    [∀ X, AddCommGroup (fiberPts X)] [∀ X, DistribMulAction GK (fiberPts X)]
    (hunramFiber : ∀ (X : FinEtO) (g : GK), g ∈ I → ∀ x : fiberPts X, g • x = x)
    (Realizes : FinEtO → Prop)
    (hRealizes : ∀ X, Realizes X ↔ Nonempty { e : fiberPts X ≃+ M //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x })
    (hrich : ∀ n : ℕ, 0 < n → ¬ (p ∣ n) → ∀ U : Subgroup GK, I ≤ U → U.Normal →
      U.FiniteIndex → ∃ X : FinEtO, Nonempty
        { e : fiberPts X ≃+ ((GK ⧸ U) → ZMod n) //
          ∀ (g : GK) (x : fiberPts X) (q : GK ⧸ U), e (g • x) q = e x (g⁻¹ • q) })
    (hprod : ∀ X Y : FinEtO, ∃ Z : FinEtO, Nonempty
        { e : fiberPts Z ≃+ fiberPts X × fiberPts Y //
          ∀ (g : GK) (z : fiberPts Z), e (g • z) = (g • (e z).1, g • (e z).2) })
    (hsub : ∀ (X : FinEtO) (S : AddSubgroup (fiberPts X)),
      (∀ (g : GK), ∀ x ∈ S, g • x ∈ S) → ∃ Y : FinEtO, Nonempty
        { e : fiberPts Y ≃+ S //
          ∀ (g : GK) (y : fiberPts Y), (e (g • y) : fiberPts X) = g • (e y : fiberPts X) }) :
    ((∃ X, Realizes X) ↔ (∀ g ∈ I, ∀ m : M, g • m = m)) ∧
    (∀ X Y, Realizes X → Realizes Y → Nonempty { e : fiberPts X ≃+ fiberPts Y //
        ∀ (g : GK) (x : fiberPts X), e (g • x) = g • e x }) := by
  classical
  have heasy := easyDirections GK I M FinEtO fiberPts hunramFiber Realizes hRealizes
  constructor
  · constructor
    · exact heasy.1
    · intro hI
      let U := (DistribMulAction.toAddAut GK M).ker
      obtain ⟨hIU, hnormal, hfinite⟩ := kernelData GK I M hI
      letI : U.Normal := hnormal
      letI : U.FiniteIndex := hfinite
      obtain ⟨ι, fi, n, hn1, ⟨e0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
      letI : Fintype ι := fi
      let e : M ≃+ ((i : ι) → ZMod (n i)) :=
        e0.trans (DirectSum.addEquivProd (fun i => ZMod (n i)))
      have hn : ∀ i, ¬ p ∣ n i := factorCoprime M p hsize ι n
        (fun i => lt_trans (by decide : 0 < 1) (hn1 i)) e
      have hcomponent (i : ι) :
          HasFiber GK FinEtO fiberPts (Coinduced GK U (n i)) := by
        obtain ⟨X, ⟨ei, hei⟩⟩ := hrich (n i)
          (lt_trans (by decide : 0 < 1) (hn1 i))
          (hn i) U hIU hnormal hfinite
        refine ⟨X, ⟨ei, ?_⟩⟩
        intro g x
        funext q
        exact hei g x q
      have hunit : HasFiber GK FinEtO fiberPts PUnit.{1} := by
        obtain ⟨X, ⟨ei, hei⟩⟩ := hrich 1 (by omega)
          (fun h => hp.ne_one (Nat.dvd_one.mp h))
          U hIU hnormal hfinite
        haveI : Unique (Coinduced GK U 1) := inferInstance
        refine ⟨X, ⟨ei.trans (AddEquiv.ofUnique : Coinduced GK U 1 ≃+ PUnit), ?_⟩⟩
        intro g x
        exact Subsingleton.elim _ _
      have hfamily : HasFiber GK FinEtO fiberPts
          ((i : ι) → Coinduced GK U (n i)) :=
        hasFiber_pi GK FinEtO fiberPts hprod ι _ hcomponent hunit
      obtain ⟨f, hf, hfeq⟩ := coinducedEmbedding GK M U le_rfl ι n e
      have hmodel : HasFiber GK FinEtO fiberPts M :=
        hasFiber_embedded GK FinEtO fiberPts hsub M _ f hf hfeq hfamily
      obtain ⟨X, hX⟩ := hmodel
      exact ⟨X, (hRealizes X).mpr hX⟩
  · exact heasy.2

end BrinonConrad_7_1_11

end PAdicHodge.Section07
