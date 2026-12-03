/- @problem
id:          NT-0295
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_3_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/305
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 1000000

namespace NT0295DoubleAnnihilator

noncomputable def zmodRootsCircleEquiv (m : ℕ) [NeZero m] :
    Multiplicative (ZMod m) ≃* rootsOfUnity m Circle := by
  let f : Multiplicative (ZMod m) →* rootsOfUnity m Circle :=
    (ZMod.rootsOfUnityAddChar m).toMonoidHom
  apply MulEquiv.ofBijective f
  exact bijective_rootsOfUnityAddChar m

noncomputable def charactersToRoots
    {A : Type*} [CommGroup A] (m : ℕ)
    (hm : ∀ a : A, a ^ m = 1) :
    (A →* Circleˣ) ≃ (A →* rootsOfUnity m Circle) where
  toFun φ :=
    { toFun := fun a => ⟨φ a, by
        change (φ a) ^ m = 1
        rw [← map_pow, hm a, map_one]⟩
      map_one' := by
        apply Subtype.ext
        exact map_one φ
      map_mul' := by
        intro a b
        apply Subtype.ext
        exact map_mul φ a b }
  invFun φ := (rootsOfUnity m Circle).subtype.comp φ
  left_inv φ := by
    apply MonoidHom.ext
    intro a
    rfl
  right_inv φ := by
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    rfl

theorem card_addHom_zmod_of_exponent
    {A : Type*} [AddCommGroup A] [Finite A]
    (m : ℕ) [NeZero m] (hm : ∀ a : A, m • a = 0) :
    Nat.card (A →+ ZMod m) = Nat.card A := by
  let hmul : ∀ a : Multiplicative A, a ^ m = 1 := by
    intro a
    exact hm a.toAdd
  let e₁ : (A →+ ZMod m) ≃
      (Multiplicative A →* Multiplicative (ZMod m)) :=
    AddMonoidHom.toMultiplicative
  let e₂ : (Multiplicative A →* Multiplicative (ZMod m)) ≃
      (Multiplicative A →* rootsOfUnity m Circle) :=
    (zmodRootsCircleEquiv m).monoidHomCongrRightEquiv
  let e₃ : (Multiplicative A →* rootsOfUnity m Circle) ≃
      (Multiplicative A →* Circleˣ) :=
    (charactersToRoots m hmul).symm
  have hcard : Nat.card (Multiplicative A →* Circleˣ) = Nat.card A := by
    haveI : NeZero (Monoid.exponent (Multiplicative A)) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    rfl
  calc
    Nat.card (A →+ ZMod m) =
        Nat.card (Multiplicative A →* Multiplicative (ZMod m)) :=
      Nat.card_congr e₁
    _ = Nat.card (Multiplicative A →* rootsOfUnity m Circle) :=
      Nat.card_congr e₂
    _ = Nat.card (Multiplicative A →* Circleˣ) :=
      Nat.card_congr e₃
    _ = Nat.card A := hcard

theorem exists_addHom_zmod_ne_zero_of_exponent
    {A : Type*} [AddCommGroup A] [Finite A]
    (m : ℕ) [NeZero m] (hm : ∀ a : A, m • a = 0)
    {a : A} (ha : a ≠ 0) :
    ∃ χ : A →+ ZMod m, χ a ≠ 0 := by
  let hmul : ∀ a : Multiplicative A, a ^ m = 1 := by
    intro a
    exact hm a.toAdd
  haveI : NeZero (Monoid.exponent (Multiplicative A)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Multiplicative A) Circle (a := Multiplicative.ofAdd a) ha
  let ψ : Multiplicative A →* Multiplicative (ZMod m) :=
    (zmodRootsCircleEquiv m).symm.toMonoidHom.comp
      ((charactersToRoots m hmul) φ)
  let χ : A →+ ZMod m := AddMonoidHom.toMultiplicative.symm ψ
  refine ⟨χ, ?_⟩
  intro hz
  apply hφ
  have hψ : ψ (Multiplicative.ofAdd a) = 1 := by
    exact hz
  have hr : (charactersToRoots m hmul) φ (Multiplicative.ofAdd a) = 1 := by
    apply (zmodRootsCircleEquiv m).symm.injective
    simpa only [ψ, MonoidHom.comp_apply, map_one] using hψ
  exact congrArg Subtype.val hr

theorem card_addHom_of_equiv_zmod
    {A M : Type*} [AddCommGroup A] [Finite A] [AddCommGroup M]
    (m : ℕ) [NeZero m] (e : M ≃+ ZMod m)
    (hm : ∀ a : A, m • a = 0) :
    Nat.card (A →+ M) = Nat.card A := by
  let h : (A →+ M) ≃ (A →+ ZMod m) := {
    toFun φ := e.toAddMonoidHom.comp φ
    invFun ψ := e.symm.toAddMonoidHom.comp ψ
    left_inv φ := by
      ext a
      exact e.symm_apply_apply (φ a)
    right_inv ψ := by
      ext a
      exact e.apply_symm_apply (ψ a)
  }
  calc
    Nat.card (A →+ M) = Nat.card (A →+ ZMod m) := Nat.card_congr h
    _ = Nat.card A := card_addHom_zmod_of_exponent m hm

theorem exists_addHom_ne_zero_of_equiv_zmod
    {A M : Type*} [AddCommGroup A] [Finite A] [AddCommGroup M]
    (m : ℕ) [NeZero m] (e : M ≃+ ZMod m)
    (hm : ∀ a : A, m • a = 0)
    {a : A} (ha : a ≠ 0) :
    ∃ χ : A →+ M, χ a ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_addHom_zmod_ne_zero_of_exponent m hm ha
  refine ⟨e.symm.toAddMonoidHom.comp φ, ?_⟩
  intro hz
  apply hφ
  have := congrArg e hz
  change e (e.symm (φ a)) = e 0 at this
  simpa only [e.apply_symm_apply, map_zero] using this

theorem intermediateField_eq_of_same_absolute_fixers
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L₁ L₂ : IntermediateField K E)
    (h : ∀ σ : E ≃ₐ[K] E,
      (∀ x ∈ L₁, σ x = x) ↔ (∀ x ∈ L₂, σ x = x)) :
    L₁ = L₂ := by
  have hfix : L₁.fixingSubgroup = L₂.fixingSubgroup := by
    ext σ
    simpa only [IntermediateField.mem_fixingSubgroup_iff] using h σ
  calc
    L₁ = IntermediateField.fixedField L₁.fixingSubgroup :=
      (InfiniteGalois.fixedField_fixingSubgroup L₁).symm
    _ = IntermediateField.fixedField L₂.fixingSubgroup := by rw [hfix]
    _ = L₂ := InfiniteGalois.fixedField_fixingSubgroup L₂

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]

/-- A subgroup of the character group which separates points is the full
character group when finite duality gives the expected cardinalities. -/
theorem separating_character_subgroup_eq_top [Finite G] [Finite M]
    (C : AddSubgroup (G →+ M))
    (hseparates : ∀ g : G, g ≠ 0 → ∃ χ : C, χ.1 g ≠ 0)
    (hdualG : Nat.card (G →+ M) = Nat.card G)
    (hdualC : Nat.card (C →+ M) = Nat.card C) : C = ⊤ := by
  classical
  letI : Finite (G →+ M) :=
    Finite.of_injective (fun χ : G →+ M => (χ : G → M)) DFunLike.coe_injective
  letI : Finite (C →+ M) :=
    Finite.of_injective (fun χ : C →+ M => (χ : C → M)) DFunLike.coe_injective
  let eval : G → (C →+ M) := fun g =>
    { toFun := fun χ => χ.1 g
      map_zero' := by simp
      map_add' := by simp }
  have hinj : Function.Injective eval := by
    intro g h hgh
    have hz : eval (g - h) = 0 := by
      apply AddMonoidHom.ext
      intro χ
      have heq := DFunLike.congr_fun hgh χ
      change χ.1 g = χ.1 h at heq
      change χ.1 (g - h) = 0
      rw [map_sub, heq, sub_self]
    by_contra hgh'
    have hne : g - h ≠ 0 := sub_ne_zero.mpr hgh'
    obtain ⟨χ, hχ⟩ := hseparates (g - h) hne
    have hzero := DFunLike.congr_fun hz χ
    change χ.1 (g - h) = 0 at hzero
    exact hχ hzero
  have hle : Nat.card G ≤ Nat.card C := by
    rw [← hdualC]
    exact Nat.card_le_card_of_injective eval hinj
  have hle' : Nat.card C ≤ Nat.card G := by
    rw [← hdualG]
    exact Nat.card_le_card_of_injective (fun χ : C => χ.1) Subtype.coe_injective
  have heq : Nat.card C = Nat.card (G →+ M) := by omega
  have hsurj : Function.Surjective (fun χ : C => χ.1) := by
    exact (Nat.bijective_iff_injective_and_card _).2
      ⟨Subtype.coe_injective, heq⟩ |>.2
  ext χ
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨ψ, hψ⟩ := hsurj χ
    simpa only [← hψ] using ψ.2

theorem separating_character_subgroup_eq_top_of_equiv_zmod
    {G M : Type*} [AddCommGroup G] [Finite G] [AddCommGroup M]
    (m : ℕ) [NeZero m] (e : M ≃+ ZMod m)
    (hG : ∀ g : G, m • g = 0)
    (C : AddSubgroup (G →+ M))
    (hseparates : ∀ g : G, g ≠ 0 → ∃ χ : C, χ.1 g ≠ 0) : C = ⊤ := by
  letI : Finite M := Finite.of_equiv (ZMod m) e.symm.toEquiv
  letI : Finite (G →+ M) :=
    Finite.of_injective (fun χ : G →+ M => (χ : G → M)) DFunLike.coe_injective
  letI : Finite C := Finite.of_injective (fun χ : C => χ.1) Subtype.coe_injective
  have hM (x : M) : m • x = 0 := by
    apply e.injective
    simp [map_nsmul, nsmul_eq_mul]
  have hC (χ : C) : m • χ = 0 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro g
    exact hM (χ.1 g)
  exact separating_character_subgroup_eq_top C hseparates
    (card_addHom_of_equiv_zmod m e hG)
    (card_addHom_of_equiv_zmod m e hC)

end NT0295DoubleAnnihilator

namespace NT0295InfiniteCorrespondence

variable (p n : ℕ) [Fact p.Prime]

private noncomputable def wittMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse (WittVector.truncate n) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
        WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

private theorem wittMap_truncate {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : WittVector p R) :
    wittMap p n f (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

private theorem wittMap_coeff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : TruncatedWittVector p n R) (i : Fin n) :
    (wittMap p n f x).coeff i = f (x.coeff i) := by
  rw [← TruncatedWittVector.truncateFun_out x]
  change (wittMap p n f (WittVector.truncate n x.out)).coeff i = _
  rw [wittMap_truncate]
  simp [WittVector.truncate, WittVector.coeff_truncateFun]

/-- Displacement of a Witt root commutes with restriction of an absolute
automorphism to a normal intermediate field. -/
theorem witt_displacement_restrict
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : IntermediateField K E) [Normal K F]
    (σ : E ≃ₐ[K] E) (β : TruncatedWittVector p n F) :
    wittMap p n σ.toRingEquiv.toRingHom
        (wittMap p n (algebraMap F E) β) -
      wittMap p n (algebraMap F E) β =
    wittMap p n (algebraMap F E)
      (wittMap p n
        (AlgEquiv.restrictNormalHom F σ).toRingEquiv.toRingHom β - β) := by
  rw [map_sub]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  simp only [wittMap_coeff]
  exact (AlgEquiv.restrictNormalHom_apply F σ (β.coeff i)).symm

/-- Every element of a Galois intermediate field lies in a finite Galois
subextension still contained in that field. -/
theorem finiteGalois_subfield_containing
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L : IntermediateField K E) [IsGalois K L]
    (x : E) (hx : x ∈ L) :
    ∃ F : FiniteGaloisIntermediateField K E,
      x ∈ F.toIntermediateField ∧ F.toIntermediateField ≤ L := by
  let F := FiniteGaloisIntermediateField.adjoin K ({x} : Set E)
  refine ⟨F, ?_, ?_⟩
  · exact FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)
  · change IntermediateField.normalClosure K
      (IntermediateField.adjoin K ({x} : Set E)) E ≤ L
    rw [IntermediateField.normalClosure_le_iff_of_normal]
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using hx)

theorem finiteGalois_restriction_nontrivial
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L : IntermediateField K E) [IsGalois K L]
    (σ : E ≃ₐ[K] E) (x : E) (hx : x ∈ L) (hmove : σ x ≠ x) :
    ∃ F : FiniteGaloisIntermediateField K E,
      F.toIntermediateField ≤ L ∧
      AlgEquiv.restrictNormalHom F σ ≠ 1 := by
  obtain ⟨F, hxF, hFL⟩ := finiteGalois_subfield_containing L x hx
  refine ⟨F, hFL, ?_⟩
  intro heq
  apply hmove
  have h := DFunLike.congr_fun heq (⟨x, hxF⟩ : F)
  simpa only [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply] using
    congrArg Subtype.val h

theorem finiteGalois_subfield_exponent
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L : IntermediateField K E) [IsGalois K L]
    (F : FiniteGaloisIntermediateField K E)
    (hFL : F.toIntermediateField ≤ L) (m : ℕ)
    (hL : ∀ σ : L ≃ₐ[K] L, σ ^ m = 1) :
    ∀ τ : F ≃ₐ[K] F, τ ^ m = 1 := by
  intro τ
  obtain ⟨σbar, hbar⟩ := AlgEquiv.restrictNormalHom_surjective E τ
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  let y : L := ⟨x.1, hFL x.2⟩
  have hσL : (AlgEquiv.restrictNormalHom L σbar) ^ m = 1 :=
    hL _
  have hfix := congrArg (fun f : L ≃ₐ[K] L => (f y).1) hσL
  rw [← map_pow] at hfix
  rw [← hbar]
  simpa only [← map_pow, AlgEquiv.restrictNormalHom_apply,
    AlgEquiv.one_apply] using hfix

theorem finiteGalois_subfield_commutative
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L : IntermediateField K E) [IsGalois K L]
    (F : FiniteGaloisIntermediateField K E)
    (hFL : F.toIntermediateField ≤ L)
    (hL : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    ∀ σ τ : F ≃ₐ[K] F, σ * τ = τ * σ := by
  intro σ τ
  obtain ⟨σbar, hσbar⟩ := AlgEquiv.restrictNormalHom_surjective E σ
  obtain ⟨τbar, hτbar⟩ := AlgEquiv.restrictNormalHom_surjective E τ
  have hcomm := hL (AlgEquiv.restrictNormalHom L σbar)
    (AlgEquiv.restrictNormalHom L τbar)
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  let y : L := ⟨x.1, hFL x.2⟩
  have heq := congrArg (fun f : L ≃ₐ[K] L => (f y).1) hcomm
  rw [← hσbar, ← hτbar]
  simpa only [← map_mul, AlgEquiv.restrictNormalHom_apply] using heq

/-- An intermediate field is determined by its finite Galois subfields. -/
theorem le_of_finiteGalois_subfields_le
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L M : IntermediateField K E) [IsGalois K L]
    (h : ∀ F : FiniteGaloisIntermediateField K E,
      F.toIntermediateField ≤ L → F.toIntermediateField ≤ M) :
    L ≤ M := by
  intro x hx
  obtain ⟨F, hxF, hFL⟩ := finiteGalois_subfield_containing L x hx
  exact h F hFL hxF

/-- Once each finite Galois subfield of `L` is generated by its radical roots,
the full field `L` is generated by all radical roots. -/
theorem eq_of_finiteGalois_subfields_generated
    {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (L M : IntermediateField K E) [IsGalois K L]
    (hML : M ≤ L)
    (h : ∀ F : FiniteGaloisIntermediateField K E,
      F.toIntermediateField ≤ L → F.toIntermediateField ≤ M) :
    M = L := le_antisymm hML (le_of_finiteGalois_subfields_le L M h)

end NT0295InfiniteCorrespondence

namespace Neukirch_ANT_IV_3_Ex3



namespace Sec3

namespace IV_3_ex3

variable (p n : ℕ) [Fact p.Prime]

/-- Coordinatewise induced ring homomorphism on truncated Witt vectors (same
construction as in `IV_3_ex2.wittMap`; duplicated so that the namespace is
self-contained). -/
noncomputable def wittMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse (WittVector.truncate n) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
        WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

/- Proof-only coefficient lemmas adapted from NT-0294 (Neukirch IV.3 Ex2),
with the prime-field kernel argument adapted from NT-0343 (Neukirch V.3 Ex3). -/
private theorem wittMap_truncate {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : WittVector p R) :
    wittMap p n f (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

private theorem wittMap_coeff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : TruncatedWittVector p n R) (i : Fin n) :
    (wittMap p n f x).coeff i = f (x.coeff i) := by
  rw [← TruncatedWittVector.truncateFun_out x]
  change (wittMap p n f (WittVector.truncate n x.out)).coeff i = _
  rw [wittMap_truncate]
  simp [WittVector.truncate, WittVector.coeff_truncateFun]

private theorem wittMap_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (wittMap p n f) := by
  intro x y h
  apply TruncatedWittVector.ext
  intro i
  apply hf
  simpa only [wittMap_coeff] using
    congrArg (TruncatedWittVector.coeff i) h

private theorem wittMap_wp {R S : Type*} [CommRing R] [CommRing S]
    [CharP R p] [CharP S p] (f : R →+* S)
    (x : TruncatedWittVector p n R) :
    wittMap p n f (wittMap p n (frobenius R p) x - x) =
      wittMap p n (frobenius S p) (wittMap p n f x) -
        wittMap p n f x := by
  rw [map_sub]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  simp only [wittMap_coeff, frobenius_def, map_pow]

variable (k kbar : Type*) [Field k] [Field kbar] [Algebra k kbar]
  [IsSepClosure k kbar] [CharP k p] [CharP kbar p]

/-- The operator `℘ : W_n(k̄) → W_n(k̄)`, `℘a = Fa - a`.  Here `F` is the Frobenius
on Witt vectors; over a ring of characteristic `p` the Witt Frobenius is the
coordinatewise `p`-th-power map (`WittVector.frobenius_eq_map_frobenius`), so we
encode `F` as `wittMap (frobenius kbar p)`. -/
noncomputable def wp :
    TruncatedWittVector p n kbar → TruncatedWittVector p n kbar :=
  fun a => wittMap p n (frobenius kbar p) a - a

/-- `μ_℘ = ker ℘`, as an additive subgroup of `W_n(k̄)` (the subgroup axioms are
proved honestly from `F` being a ring homomorphism). -/
noncomputable def muWp : AddSubgroup (TruncatedWittVector p n kbar) where
  carrier := {a | wp p n kbar a = 0}
  zero_mem' := by simp [wp]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, wp, map_add] at ha hb ⊢
    linear_combination ha + hb
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, wp, map_neg] at ha ⊢
    linear_combination -ha

/-- **Neukirch IV.§3, Exercise 3, first claim** (p. 283).
"Show that the operator `℘ : W_n(k̄) → W_n(k̄)`, `℘a = Fa - a`, is a homomorphism …"

I.e. `℘` is (the underlying function of) a homomorphism of the additive group
`W_n(k̄)`. -/
theorem statement_a (hn : 1 ≤ n) :
    ∃ h : TruncatedWittVector p n kbar →+ TruncatedWittVector p n kbar,
      ∀ a, h a = wp p n kbar a := by
  refine ⟨(wittMap p n (frobenius kbar p)).toAddMonoidHom - AddMonoidHom.id _, ?_⟩
  intro a
  rfl

private noncomputable def constMap :
    TruncatedWittVector p n (ZMod p) →+*
      TruncatedWittVector p n kbar :=
  wittMap p n (ZMod.castHom (dvd_refl p) kbar)

private theorem constMap_injective : Function.Injective (constMap p n kbar) :=
  wittMap_injective p n _ (ZMod.castHom (dvd_refl p) kbar).injective

private theorem constMap_range_eq_mu :
    Set.range (constMap p n kbar) =
      {x : TruncatedWittVector p n kbar | x ∈ muWp p n kbar} := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change wittMap p n (frobenius kbar p) (constMap p n kbar y) -
      constMap p n kbar y = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    rw [wittMap_coeff]
    change ((constMap p n kbar y).coeff i) ^ p =
      (constMap p n kbar y).coeff i
    change ((wittMap p n (ZMod.castHom (dvd_refl p) kbar) y).coeff i) ^ p =
      (wittMap p n (ZMod.castHom (dvd_refl p) kbar) y).coeff i
    rw [wittMap_coeff]
    rw [← map_pow, ZMod.pow_card]
  · intro hx
    have hfix : wittMap p n (frobenius kbar p) x = x := by
      apply sub_eq_zero.mp
      exact hx
    have hcoeff (i : Fin n) : (x.coeff i) ^ p = x.coeff i := by
      simpa only [wittMap_coeff, frobenius_def] using
        congrArg (TruncatedWittVector.coeff i) hfix
    have hpre (i : Fin n) : ∃ z : ZMod p,
        ZMod.castHom (dvd_refl p) kbar z = x.coeff i := by
      have hbot : x.coeff i ∈ (⊥ : Subfield kbar) :=
        (Subfield.mem_bot_iff_pow_eq_self kbar p).mpr (hcoeff i)
      rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
      exact RingHom.mem_fieldRange.mp hbot
    let y : TruncatedWittVector p n (ZMod p) :=
      TruncatedWittVector.mk p (fun i => Classical.choose (hpre i))
    refine ⟨y, ?_⟩
    apply TruncatedWittVector.ext
    intro i
    simpa [y, constMap, wittMap_coeff] using
      (Classical.choose_spec (hpre i))

private noncomputable def constEquiv :
    TruncatedWittVector p n (ZMod p) ≃+ muWp p n kbar := by
  let f : TruncatedWittVector p n (ZMod p) →+ muWp p n kbar :=
    (constMap p n kbar).toAddMonoidHom.codRestrict _ (by
      intro x
      change constMap p n kbar x ∈ muWp p n kbar
      change constMap p n kbar x ∈
        {y : TruncatedWittVector p n kbar | y ∈ muWp p n kbar}
      rw [← constMap_range_eq_mu p n kbar]
      exact ⟨x, rfl⟩)
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    apply constMap_injective p n kbar
    exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩
    have hh : x ∈ Set.range (constMap p n kbar) := by
      rw [constMap_range_eq_mu]
      exact hx
    obtain ⟨y, hy⟩ := hh
    refine ⟨y, ?_⟩
    apply Subtype.ext
    exact hy

private theorem muWp_nsmul_eq_zero (x : muWp p n kbar) :
    (p ^ n) • x = 0 := by
  obtain ⟨y, rfl⟩ := (constEquiv p n kbar).surjective x
  haveI : CharP (TruncatedWittVector p n (ZMod p)) (p ^ n) :=
    TruncatedWittVector.charP_zmod p n
  have hcast : (p ^ n : TruncatedWittVector p n (ZMod p)) = 0 :=
    by simpa only [Nat.cast_pow] using
      (CharP.cast_eq_zero_iff (TruncatedWittVector p n (ZMod p))
        (p ^ n) (p ^ n)).mpr dvd_rfl
  have hy : (p ^ n) • y = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, hcast, zero_mul]
  simpa only [map_nsmul, map_zero] using congrArg (constEquiv p n kbar) hy

private theorem scalarAS_surjective (E : Type*) [Field E] [IsSepClosed E]
    [CharP E p] : Function.Surjective (fun t : E => t ^ p - t) := by
  intro c
  obtain ⟨t, ht⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : E) (-1) (-c) (dvd_refl p)
      (Fact.out : p.Prime).two_le (by simp)
  refine ⟨t, ?_⟩
  linear_combination ht

private noncomputable def fullWp (E : Type*) [CommRing E] :
    WittVector p E →+ WittVector p E :=
  WittVector.frobenius.toAddMonoidHom - AddMonoidHom.id _

private theorem fullWp_correction_coeff (E : Type*) [Field E] [CharP E p]
    (m : ℕ) (t : E) :
    ((WittVector.frobenius (WittVector.verschiebung^[m]
        (WittVector.mk p fun i => if i = 0 then t else 0))) -
      (WittVector.verschiebung^[m]
        (WittVector.mk p fun i => if i = 0 then t else 0))).coeff m =
      t ^ p - t := by
  let z : WittVector p E := WittVector.mk p fun i => if i = 0 then t else 0
  have hcomm : WittVector.frobenius (WittVector.verschiebung^[m] z) =
      WittVector.verschiebung^[m] (WittVector.frobenius z) := by
    exact (WittVector.verschiebung_frobenius_comm.iterate_left m z).symm
  rw [show WittVector.verschiebung^[m]
      (WittVector.mk p fun i => if i = 0 then t else 0) =
      WittVector.verschiebung^[m] z from rfl, hcomm]
  clear hcomm
  have hsub (a b : WittVector p E) :
      WittVector.verschiebung^[m] (a - b) =
      WittVector.verschiebung^[m] a -
        WittVector.verschiebung^[m] b := by
    induction m generalizing a b with
    | zero => rfl
    | succ q ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sub]
  rw [← hsub]
  have hc := WittVector.iterate_verschiebung_coeff
    (WittVector.frobenius z - z) m 0
  have hc' : ((WittVector.verschiebung^[m]
      (WittVector.frobenius z - z))).coeff m =
      (WittVector.frobenius z - z).coeff 0 := by
    simpa only [Nat.zero_add] using hc
  rw [hc']
  rw [WittVector.sub_coeff, WittVector.wittSub_zero]
  simp [WittVector.peval, WittVector.coeff_frobenius_charP, z]

private theorem fullWp_approx_surjective (E : Type*) [Field E]
    [IsSepClosed E] [CharP E p] (x : WittVector p E) :
    ∀ m : ℕ, ∃ y : WittVector p E,
      ∀ i < m, (fullWp p E y).coeff i = x.coeff i := by
  intro m
  induction m with
  | zero => exact ⟨0, by intro i hi; omega⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    let d : WittVector p E := x - fullWp p E y
    have hd : ∀ i < m, d.coeff i = 0 := by
      intro i hi
      have hEq : ∀ j < m, x.coeff j =
          (fullWp p E y).coeff j := by
        intro j hj
        exact (hy j hj).symm
      exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero).mp hEq i hi
    obtain ⟨t, ht⟩ := scalarAS_surjective p E ((d.shift m).coeff 0)
    let z : WittVector p E := WittVector.verschiebung^[m]
      (WittVector.mk p fun i => if i = 0 then t else 0)
    have hzlow : ∀ i < m, (fullWp p E z).coeff i = 0 := by
      intro i hi
      have hzi : z.coeff i = 0 :=
        WittVector.iterate_verschiebung_coeff_eq_zero _ hi
      have heq : ∀ j < m, (WittVector.frobenius z).coeff j = z.coeff j := by
        intro j hj
        rw [WittVector.coeff_frobenius_charP]
        rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj]
        exact zero_pow (Fact.out : p.Prime).ne_zero
      exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero).mp heq i hi
    have hzn : (fullWp p E z).coeff m = d.coeff m := by
      change (WittVector.frobenius z - z).coeff m = d.coeff m
      rw [show d.coeff m = (d.shift m).coeff 0 by simp [WittVector.shift_coeff]]
      exact (fullWp_correction_coeff p E m t).trans ht
    have hprefix : ∀ i < m + 1,
        (fullWp p E z).coeff i = d.coeff i := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [hzlow i hlt, hd i hlt]
      · exact hzn
    refine ⟨y + z, ?_⟩
    intro i hi
    have htrunc : (WittVector.truncate (m + 1))
        (fullWp p E z) =
        (WittVector.truncate (m + 1)) d := by
      ext j
      exact hprefix j j.isLt
    have htotal : (WittVector.truncate (m + 1))
        (fullWp p E (y + z)) =
        (WittVector.truncate (m + 1)) x := by
      rw [map_add, map_add, htrunc]
      simp [d]
    exact congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) htotal

include k in
private theorem wp_surjective :
    Function.Surjective (wp p n kbar) := by
  letI : IsSepClosed kbar := IsSepClosure.sep_closed k
  intro x
  let a : WittVector p kbar := x.out
  obtain ⟨y, hy⟩ := fullWp_approx_surjective p kbar a n
  refine ⟨WittVector.truncate n y, ?_⟩
  apply TruncatedWittVector.ext
  intro i
  have hnat := hy i i.isLt
  have hcompat : wp p n kbar (WittVector.truncate n y) =
      WittVector.truncate n (fullWp p kbar y) := by
    change wittMap p n (frobenius kbar p) (WittVector.truncate n y) -
      WittVector.truncate n y =
      WittVector.truncate n (WittVector.frobenius y - y)
    rw [map_sub]
    congr 1
    apply TruncatedWittVector.ext
    intro j
    rw [wittMap_coeff, WittVector.coeff_truncate,
      WittVector.coeff_truncate, WittVector.coeff_frobenius_charP]
    rfl
  rw [hcompat, WittVector.coeff_truncate]
  simpa only [a, TruncatedWittVector.coeff_out] using hnat

/-- **Neukirch IV.§3, Exercise 3, second claim** (p. 283).
"… with cyclic kernel `μ_℘` of order `pⁿ`."  The kernel `μ_℘ = ker ℘ ⊆ W_n(k̄)` is a
cyclic group of order `pⁿ` (indeed `μ_℘ = W_n(𝔽_p) ≅ ℤ/pⁿℤ`). -/
theorem statement_b (hn : 1 ≤ n) :
    IsAddCyclic (muWp p n kbar) ∧ Nat.card (muWp p n kbar) = p ^ n := by
  constructor
  · exact ((constEquiv p n kbar).isAddCyclic).mp
      ((TruncatedWittVector.zmodEquivTrunc p n).toAddEquiv.isAddCyclic.mp inferInstance)
  · rw [Nat.card_congr (constEquiv p n kbar).toEquiv.symm]
    rw [Nat.card_eq_fintype_card, TruncatedWittVector.card_zmod]

/-- `℘` on the base level `W_n(k)`, bundled as an additive homomorphism (the
homomorphism property is immediate from `F` being a ring homomorphism, so it can be
supplied honestly here; the *exercise's* claim about `℘` is `statement_a`). -/
noncomputable def wpBase :
    TruncatedWittVector p n k →+ TruncatedWittVector p n k :=
  AddMonoidHom.mk' (fun a => wittMap p n (frobenius k p) a - a) (fun a b => by
    simp only [map_add]; ring)

/-- The set of coordinates of all Witt vectors in `℘⁻¹(Δ) ⊆ W_n(k̄)`, for a subgroup
`Δ ⊆ W_n(k)`.  Adjoining this set to `k` produces the field `k(℘⁻¹(Δ))` of the
Kummer correspondence (a Witt vector is fixed by an automorphism iff all its
coordinates are, so adjoining the coordinates is exactly the book's `K(℘⁻¹(Δ))`,
the fixed field of `{σ ∈ G_k | βᵒ = β for all β ∈ ℘⁻¹(Δ)}`). -/
def wpPreimageCoords (Δ : AddSubgroup (TruncatedWittVector p n k)) : Set kbar :=
  {c | ∃ α : TruncatedWittVector p n kbar,
    (∃ d ∈ Δ, wp p n kbar α = wittMap p n (algebraMap k kbar) d) ∧
    ∃ i : Fin n, α.coeff i = c}

omit [IsSepClosure k kbar] in
private theorem wittMap_fixes_constants
    (σ : kbar ≃ₐ[k] kbar)
    (a : TruncatedWittVector p n (ZMod p)) :
    wittMap p n σ.toRingEquiv.toRingHom (constMap p n kbar a) =
      constMap p n kbar a := by
  apply TruncatedWittVector.ext
  intro i
  simp only [constMap, wittMap_coeff]
  exact RingHom.congr_fun (Subsingleton.elim
    (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) kbar))
    (ZMod.castHom (dvd_refl p) kbar)) (a.coeff i)

omit [IsSepClosure k kbar] in
private theorem wittMap_fixes_mu
    (σ : kbar ≃ₐ[k] kbar) (a : muWp p n kbar) :
    wittMap p n σ.toRingEquiv.toRingHom a.1 = a.1 := by
  obtain ⟨b, hb⟩ := (constEquiv p n kbar).surjective a
  have ha : constMap p n kbar b = a.1 := congrArg Subtype.val hb
  rw [← ha]
  exact wittMap_fixes_constants p n k kbar σ b

omit [IsSepClosure k kbar] in
private theorem wittMap_fixes_base
    (σ : kbar ≃ₐ[k] kbar)
    (a : TruncatedWittVector p n k) :
    wittMap p n σ.toRingEquiv.toRingHom
        (wittMap p n (algebraMap k kbar) a) =
      wittMap p n (algebraMap k kbar) a := by
  apply TruncatedWittVector.ext
  intro i
  simp only [wittMap_coeff]
  exact σ.commutes (a.coeff i)

omit [IsSepClosure k kbar] in
private theorem root_displacement_mem_mu
    (σ : kbar ≃ₐ[k] kbar) (a : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (ha : wp p n kbar a = wittMap p n (algebraMap k kbar) d) :
    wittMap p n σ.toRingEquiv.toRingHom a - a ∈ muWp p n kbar := by
  change wp p n kbar
      (wittMap p n σ.toRingEquiv.toRingHom a - a) = 0
  have hwp : wp p n kbar
      (wittMap p n σ.toRingEquiv.toRingHom a) =
      wittMap p n σ.toRingEquiv.toRingHom (wp p n kbar a) := by
    exact (wittMap_wp p n σ.toRingEquiv.toRingHom a).symm
  have hadd : wp p n kbar
      (wittMap p n σ.toRingEquiv.toRingHom a - a) =
      wp p n kbar (wittMap p n σ.toRingEquiv.toRingHom a) -
        wp p n kbar a := by
    unfold wp
    rw [map_sub]
    abel
  rw [hadd, hwp, ha, wittMap_fixes_base p n k kbar σ d, sub_self]

private theorem wpPreimageCoords_mapsTo
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (σ : kbar ≃ₐ[k] kbar) :
    Set.MapsTo σ (wpPreimageCoords p n k kbar Δ)
      (wpPreimageCoords p n k kbar Δ) := by
  rintro c ⟨α, ⟨d, hdΔ, hα⟩, i, rfl⟩
  let α' := wittMap p n σ.toRingEquiv.toRingHom α
  refine ⟨α', ⟨d, hdΔ, ?_⟩, i, ?_⟩
  · change wp p n kbar (wittMap p n σ.toRingEquiv.toRingHom α) = _
    unfold wp
    rw [← wittMap_wp p n σ.toRingEquiv.toRingHom α, ← wp, hα]
    exact wittMap_fixes_base p n k kbar σ d
  · exact wittMap_coeff p n σ.toRingEquiv.toRingHom α i

private theorem wpPreimageCoords_image
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (σ : kbar ≃ₐ[k] kbar) :
    σ '' wpPreimageCoords p n k kbar Δ =
      wpPreimageCoords p n k kbar Δ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, hc, rfl⟩
    exact wpPreimageCoords_mapsTo p n k kbar Δ σ hc
  · intro c hc
    refine ⟨σ.symm c, wpPreimageCoords_mapsTo p n k kbar Δ σ.symm hc, ?_⟩
    exact σ.apply_symm_apply c

private theorem wpPreimageField_map
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (σ : kbar ≃ₐ[k] kbar) :
    (IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)).map σ =
      IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ) := by
  rw [IntermediateField.adjoin_map]
  congr 1
  exact wpPreimageCoords_image p n k kbar Δ σ

private theorem wpPreimageField_isGalois
    (Δ : AddSubgroup (TruncatedWittVector p n k)) :
    IsGalois k (IntermediateField.adjoin k
      (wpPreimageCoords p n k kbar Δ)) := by
  rw [isGalois_iff]
  constructor
  · infer_instance
  · rw [IntermediateField.normal_iff_forall_map_eq']
    exact wpPreimageField_map p n k kbar Δ

private theorem root_difference_mem_mu
    (α β : TruncatedWittVector p n kbar)
    (hαβ : wp p n kbar α = wp p n kbar β) :
    α - β ∈ muWp p n kbar := by
  change wp p n kbar (α - β) = 0
  change (wittMap p n (frobenius kbar p)) (α - β) - (α - β) = 0
  rw [map_sub]
  have hαβ' :
      (wittMap p n (frobenius kbar p)) α - α =
        (wittMap p n (frobenius kbar p)) β - β := hαβ
  linear_combination hαβ'

omit [IsSepClosure k kbar] in
private theorem root_difference_fixed
    (α β : TruncatedWittVector p n kbar)
    (hαβ : wp p n kbar α = wp p n kbar β)
    (σ : kbar ≃ₐ[k] kbar) :
    wittMap p n σ.toRingEquiv.toRingHom (α - β) = α - β :=
  wittMap_fixes_mu p n k kbar σ ⟨α - β, root_difference_mem_mu p n kbar α β hαβ⟩

omit [IsSepClosure k kbar] in
private theorem root_displacement_add
    (σ τ : kbar ≃ₐ[k] kbar)
    (α : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d) :
    wittMap p n (σ * τ).toRingEquiv.toRingHom α - α =
      (wittMap p n σ.toRingEquiv.toRingHom α - α) +
        (wittMap p n τ.toRingEquiv.toRingHom α - α) := by
  have hfixed := wittMap_fixes_mu p n k kbar σ
    ⟨wittMap p n τ.toRingEquiv.toRingHom α - α,
      root_displacement_mem_mu p n k kbar τ α d hα⟩
  have hfun :
      wittMap p n (σ * τ).toRingEquiv.toRingHom α =
        wittMap p n σ.toRingEquiv.toRingHom
          (wittMap p n τ.toRingEquiv.toRingHom α) := by
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff]
    rfl
  rw [hfun]
  have hfixed' : wittMap p n σ.toRingEquiv.toRingHom
      (wittMap p n τ.toRingEquiv.toRingHom α - α) =
      wittMap p n τ.toRingEquiv.toRingHom α - α := hfixed
  rw [map_sub] at hfixed'
  linear_combination hfixed'

private theorem root_displacement_pow
    (σ : kbar ≃ₐ[k] kbar)
    (α : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d)
    (m : ℕ) :
    wittMap p n (σ ^ m).toRingEquiv.toRingHom α - α =
      m • (wittMap p n σ.toRingEquiv.toRingHom α - α) := by
  induction m with
  | zero =>
      simp only [pow_zero, zero_nsmul]
      have hident : wittMap p n (1 : kbar ≃ₐ[k] kbar).toRingEquiv.toRingHom α = α := by
        apply TruncatedWittVector.ext
        intro i
        simp only [wittMap_coeff]
        rfl
      rw [hident, sub_self]
  | succ m ih =>
      rw [pow_succ, root_displacement_add p n k kbar (σ ^ m) σ α d hα, ih]
      exact (succ_nsmul _ _).symm

private theorem root_displacement_pow_fixed
    (σ : kbar ≃ₐ[k] kbar)
    (α : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d) :
    wittMap p n (σ ^ (p ^ n)).toRingEquiv.toRingHom α = α := by
  have hpow := root_displacement_pow p n k kbar σ α d hα (p ^ n)
  have hker := muWp_nsmul_eq_zero p n kbar
    ⟨_, root_displacement_mem_mu p n k kbar σ α d hα⟩
  have hzero : (p ^ n) • (wittMap p n σ.toRingEquiv.toRingHom α - α) = 0 :=
    congrArg Subtype.val hker
  rw [hzero] at hpow
  exact sub_eq_zero.mp hpow

private theorem root_actions_commute
    (σ τ : kbar ≃ₐ[k] kbar)
    (α : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d) :
    wittMap p n (σ * τ).toRingEquiv.toRingHom α =
      wittMap p n (τ * σ).toRingEquiv.toRingHom α := by
  have hστ := root_displacement_add p n k kbar σ τ α d hα
  have hτσ := root_displacement_add p n k kbar τ σ α d hα
  have h :
      wittMap p n (σ * τ).toRingEquiv.toRingHom α - α =
      wittMap p n (τ * σ).toRingEquiv.toRingHom α - α := by
    rw [hστ, hτσ]
    exact add_comm _ _
  exact sub_left_injective h

omit [IsSepClosure k kbar] in
private noncomputable def rootCharacter
    (α : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d) :
    Additive (kbar ≃ₐ[k] kbar) →+ muWp p n kbar where
  toFun σ := ⟨wittMap p n σ.toMul.toRingEquiv.toRingHom α - α,
    root_displacement_mem_mu p n k kbar σ.toMul α d hα⟩
  map_zero' := by
    apply Subtype.ext
    change wittMap p n (1 : kbar ≃ₐ[k] kbar).toRingEquiv.toRingHom α - α = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    rw [wittMap_coeff]
    rfl
  map_add' σ τ := by
    apply Subtype.ext
    exact root_displacement_add p n k kbar σ.toMul τ.toMul α d hα

omit [IsSepClosure k kbar] in
private theorem rootCharacter_eq_of_same_wp
    (α β : TruncatedWittVector p n kbar)
    (d : TruncatedWittVector p n k)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d)
    (hβ : wp p n kbar β = wittMap p n (algebraMap k kbar) d) :
    rootCharacter p n k kbar α d hα = rootCharacter p n k kbar β d hβ := by
  apply AddMonoidHom.ext
  intro σ
  apply Subtype.ext
  have hfixed := root_difference_fixed p n k kbar α β (hα.trans hβ.symm) σ.toMul
  rw [map_sub] at hfixed
  change wittMap p n σ.toMul.toRingEquiv.toRingHom α - α =
    wittMap p n σ.toMul.toRingEquiv.toRingHom β - β
  linear_combination hfixed

private noncomputable def chosenRoot (d : TruncatedWittVector p n k) :
    TruncatedWittVector p n kbar :=
  Classical.choose (wp_surjective p n k kbar (wittMap p n (algebraMap k kbar) d))

private theorem chosenRoot_spec (d : TruncatedWittVector p n k) :
    wp p n kbar (chosenRoot p n k kbar d) =
      wittMap p n (algebraMap k kbar) d :=
  Classical.choose_spec (wp_surjective p n k kbar (wittMap p n (algebraMap k kbar) d))

private noncomputable def baseCharacter (d : TruncatedWittVector p n k) :
    Additive (kbar ≃ₐ[k] kbar) →+ muWp p n kbar :=
  rootCharacter p n k kbar (chosenRoot p n k kbar d) d
    (chosenRoot_spec p n k kbar d)

private theorem baseCharacter_eq_rootCharacter
    (d : TruncatedWittVector p n k)
    (α : TruncatedWittVector p n kbar)
    (hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d) :
    baseCharacter p n k kbar d = rootCharacter p n k kbar α d hα :=
  rootCharacter_eq_of_same_wp p n k kbar _ α d
    (chosenRoot_spec p n k kbar d) hα

private noncomputable def baseCharacterHom :
    TruncatedWittVector p n k →+
      (Additive (kbar ≃ₐ[k] kbar) →+ muWp p n kbar) where
  toFun := baseCharacter p n k kbar
  map_zero' := by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    let α : TruncatedWittVector p n kbar := 0
    have hα : wp p n kbar α = wittMap p n (algebraMap k kbar) 0 := by
      simp [α, wp]
    rw [baseCharacter_eq_rootCharacter p n k kbar 0 α hα]
    simp [rootCharacter, α]
  map_add' d e := by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    let α := chosenRoot p n k kbar d
    let β := chosenRoot p n k kbar e
    have hα := chosenRoot_spec p n k kbar d
    have hβ := chosenRoot_spec p n k kbar e
    have hsum : wp p n kbar (α + β) =
        wittMap p n (algebraMap k kbar) (d + e) := by
      change (wittMap p n (frobenius kbar p)) (α + β) - (α + β) = _
      rw [map_add, map_add]
      change wp p n kbar α = _ at hα
      change wp p n kbar β = _ at hβ
      change (wittMap p n (frobenius kbar p)) α - α = _ at hα
      change (wittMap p n (frobenius kbar p)) β - β = _ at hβ
      rw [← hα, ← hβ]
      abel
    rw [baseCharacter_eq_rootCharacter p n k kbar (d + e) (α + β) hsum]
    change wittMap p n σ.toMul.toRingEquiv.toRingHom (α + β) - (α + β) =
      (wittMap p n σ.toMul.toRingEquiv.toRingHom α - α) +
      (wittMap p n σ.toMul.toRingEquiv.toRingHom β - β)
    rw [map_add]
    abel

private theorem baseCharacterHom_mem_ker_iff
    (d : TruncatedWittVector p n k) :
    d ∈ AddMonoidHom.ker (baseCharacterHom p n k kbar) ↔
      d ∈ (wpBase p n k).range := by
  constructor
  · intro hd
    let α := chosenRoot p n k kbar d
    have hα := chosenRoot_spec p n k kbar d
    have hfix (σ : kbar ≃ₐ[k] kbar) :
        wittMap p n σ.toRingEquiv.toRingHom α = α := by
      have hz : (baseCharacterHom p n k kbar) d = 0 :=
        AddMonoidHom.mem_ker.mp hd
      have hzσ := DFunLike.congr_fun hz (Additive.ofMul σ)
      have hroot := congrArg Subtype.val hzσ
      change wittMap p n σ.toRingEquiv.toRingHom α - α = 0 at hroot
      exact sub_eq_zero.mp hroot
    have hcoeff (i : Fin n) : ∃ x : k, algebraMap k kbar x = α.coeff i := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (K := kbar)
        (α.coeff i)).mpr
      intro σ
      simpa only [wittMap_coeff] using
        congrArg (TruncatedWittVector.coeff i) (hfix σ)
    let b : TruncatedWittVector p n k :=
      TruncatedWittVector.mk p (fun i => Classical.choose (hcoeff i))
    have hbα : wittMap p n (algebraMap k kbar) b = α := by
      apply TruncatedWittVector.ext
      intro i
      rw [wittMap_coeff]
      exact Classical.choose_spec (hcoeff i)
    refine ⟨b, ?_⟩
    apply wittMap_injective p n (algebraMap k kbar)
      (RingHom.injective (algebraMap k kbar))
    change wittMap p n (algebraMap k kbar)
        (wittMap p n (frobenius k p) b - b) =
      wittMap p n (algebraMap k kbar) d
    rw [wittMap_wp, hbα]
    exact hα
  · rintro ⟨b, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    let α := wittMap p n (algebraMap k kbar) b
    have hα : wp p n kbar α =
        wittMap p n (algebraMap k kbar) ((wpBase p n k) b) := by
      exact (wittMap_wp p n (algebraMap k kbar) b).symm
    change ↑((baseCharacter p n k kbar ((wpBase p n k) b)) σ) =
      (0 : TruncatedWittVector p n kbar)
    rw [baseCharacter_eq_rootCharacter p n k kbar _ α hα]
    change wittMap p n σ.toMul.toRingEquiv.toRingHom α - α = 0
    rw [wittMap_fixes_base p n k kbar σ.toMul b, sub_self]

private theorem wpPreimageField_galois_commutative
    (Δ : AddSubgroup (TruncatedWittVector p n k)) :
    ∀ σ τ : (IntermediateField.adjoin k
        (wpPreimageCoords p n k kbar Δ)) ≃ₐ[k]
        (IntermediateField.adjoin k
          (wpPreimageCoords p n k kbar Δ)),
      σ * τ = τ * σ := by
  let L := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)
  letI : IsGalois k L := wpPreimageField_isGalois p n k kbar Δ
  intro σ τ
  obtain ⟨σbar, hσbar⟩ :=
    AlgEquiv.restrictNormalHom_surjective kbar σ
  obtain ⟨τbar, hτbar⟩ :=
    AlgEquiv.restrictNormalHom_surjective kbar τ
  apply AlgEquiv.ext
  intro x
  have heq : (σ * τ).toAlgHom = (τ * σ).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext k
    intro c hc
    have hcL := IntermediateField.subset_adjoin k _ hc
    obtain ⟨α, ⟨d, hd, hα⟩, i, hi⟩ := hc
    apply Subtype.ext
    change (((σ * τ) ⟨c, hcL⟩ : L) : kbar) =
      (((τ * σ) ⟨c, hcL⟩ : L) : kbar)
    rw [← hσbar, ← hτbar]
    simpa only [← map_mul, AlgEquiv.restrictNormalHom_apply, ← hi, wittMap_coeff] using
      congrArg (TruncatedWittVector.coeff i)
      (root_actions_commute p n k kbar σbar τbar α d hα)
  exact DFunLike.congr_fun heq x

private theorem wpPreimageField_galois_exponent
    (Δ : AddSubgroup (TruncatedWittVector p n k)) :
    ∀ σ : (IntermediateField.adjoin k
        (wpPreimageCoords p n k kbar Δ)) ≃ₐ[k]
        (IntermediateField.adjoin k
          (wpPreimageCoords p n k kbar Δ)),
      σ ^ p ^ n = 1 := by
  let L := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)
  letI : IsGalois k L := wpPreimageField_isGalois p n k kbar Δ
  intro σ
  obtain ⟨σbar, hσbar⟩ :=
    AlgEquiv.restrictNormalHom_surjective kbar σ
  apply AlgEquiv.ext
  intro x
  have heq : (σ ^ p ^ n).toAlgHom = (1 : L ≃ₐ[k] L).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext k
    intro c hc
    have hcL := IntermediateField.subset_adjoin k _ hc
    obtain ⟨α, ⟨d, hd, hα⟩, i, hi⟩ := hc
    apply Subtype.ext
    change (((σ ^ p ^ n) ⟨c, hcL⟩ : L) : kbar) = c
    rw [← hσbar]
    have hroot := root_displacement_pow_fixed p n k kbar σbar α d hα
    simpa only [← map_pow, AlgEquiv.restrictNormalHom_apply, ← hi,
      wittMap_coeff] using congrArg (TruncatedWittVector.coeff i) hroot
  exact DFunLike.congr_fun heq x

private theorem fixes_wpPreimageField_iff
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (σ : kbar ≃ₐ[k] kbar) :
    (∀ c ∈ IntermediateField.adjoin k
      (wpPreimageCoords p n k kbar Δ), σ c = c) ↔
      ∀ d ∈ Δ, (baseCharacter p n k kbar d) (Additive.ofMul σ) = 0 := by
  constructor
  · intro hfix d hd
    let α := chosenRoot p n k kbar d
    have hα := chosenRoot_spec p n k kbar d
    apply Subtype.ext
    change wittMap p n σ.toRingEquiv.toRingHom α - α = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    rw [wittMap_coeff]
    exact hfix (α.coeff i) (IntermediateField.subset_adjoin k _
      ⟨α, ⟨d, hd, hα⟩, i, rfl⟩)
  · intro hchar c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
        obtain ⟨α, ⟨d, hd, hα⟩, i, hi⟩ := hc
        have hz := congrArg Subtype.val (hchar d hd)
        have hchoice := baseCharacter_eq_rootCharacter p n k kbar d α hα
        rw [hchoice] at hz
        change wittMap p n σ.toRingEquiv.toRingHom α - α = 0 at hz
        have hroot := sub_eq_zero.mp hz
        rw [← hi]
        simpa only [wittMap_coeff] using
          congrArg (TruncatedWittVector.coeff i) hroot
    | algebraMap a => exact σ.commutes a
    | add x y hx hy ihx ihy => simp [ihx, ihy]
    | inv x hx ihx => simp [ihx]
    | mul x y hx hy ihx ihy => simp [ihx, ihy]

private theorem additiveHilbert90
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → L)
    (hf : ∀ σ τ, f (σ * τ) = σ (f τ) + f σ) :
    ∃ b : L, ∀ σ, σ b - b = f σ := by
  obtain ⟨t, ht⟩ := (Algebra.trace_surjective K L) 1
  let b : L := -∑ τ : L ≃ₐ[K] L, f τ * τ t
  refine ⟨b, fun σ => ?_⟩
  have htrace : ∑ τ : L ≃ₐ[K] L, τ t = 1 := by
    rw [← trace_eq_sum_automorphisms t, ht, map_one]
  have hreindex :
      ∑ τ : L ≃ₐ[K] L, f (σ * τ) * (σ * τ) t =
        ∑ τ : L ≃ₐ[K] L, f τ * τ t := by
    exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ)
      _ _ (fun _ => rfl)
  change σ (-∑ τ, f τ * τ t) - (-∑ τ, f τ * τ t) = f σ
  rw [map_neg, map_sum]
  simp_rw [map_mul]
  have hsigma (τ : L ≃ₐ[K] L) : σ (f τ) = f (σ * τ) - f σ :=
    eq_sub_of_add_eq (hf σ τ).symm
  have hsigmatrace : ∑ τ : L ≃ₐ[K] L, σ (τ t) = 1 := by
    rw [← map_sum, htrace, map_one]
  simp_rw [hsigma, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsigmatrace, mul_one]
  change -((∑ τ, f (σ * τ) * (σ * τ) t) - f σ) - -∑ τ, f τ * τ t = f σ
  rw [hreindex]
  abel

private theorem truncatedWitt_isUnit_of_coeff_zero_ne_zero
    {E : Type*} [Field E] [CharP E p]
    (x : TruncatedWittVector p n E) (hn : 0 < n)
    (hx : x.coeff ⟨0, hn⟩ ≠ 0) : IsUnit x := by
  have hfull : IsUnit x.out :=
    WittVector.isUnit_of_coeff_zero_ne_zero x.out (by
      rw [TruncatedWittVector.coeff_out x ⟨0, hn⟩]
      exact hx)
  have htrunc := (WittVector.truncate n).isUnit_map hfull
  change IsUnit (WittVector.truncateFun n x.out) at htrunc
  rwa [TruncatedWittVector.truncateFun_out] at htrunc

private theorem truncatedWittConstantCoeff_add
    {E : Type*} [Field E]
    (x y : TruncatedWittVector p n E) (hn : 0 < n) :
    (x + y).coeff ⟨0, hn⟩ = x.coeff ⟨0, hn⟩ + y.coeff ⟨0, hn⟩ := by
  rw [← TruncatedWittVector.truncateFun_out x,
    ← TruncatedWittVector.truncateFun_out y]
  rw [← WittVector.truncateFun_add]
  simp only [WittVector.coeff_truncateFun, WittVector.add_coeff_zero]

private theorem truncatedWittConstantCoeff_sum
    {E : Type*} [Field E]
    {J : Type*} [Fintype J]
    (f : J → TruncatedWittVector p n E) (hn : 0 < n) :
    (∑ j, f j).coeff ⟨0, hn⟩ = ∑ j, (f j).coeff ⟨0, hn⟩ := by
  classical
  have hsum (s : Finset J) :
      (s.sum f).coeff ⟨0, hn⟩ = s.sum (fun j => (f j).coeff ⟨0, hn⟩) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, TruncatedWittVector.coeff_zero]
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [truncatedWittConstantCoeff_add p n _ _ hn, ih]
  exact hsum Finset.univ

private theorem wittTraceOne
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p] (hn : 0 < n) :
    ∃ u : TruncatedWittVector p n L,
      ∑ σ : L ≃ₐ[K] L,
        wittMap p n σ.toRingEquiv.toRingHom u = 1 := by
  classical
  obtain ⟨t, ht⟩ := (Algebra.trace_surjective K L) 1
  let v : TruncatedWittVector p n L :=
    TruncatedWittVector.mk p (fun i => if (i : ℕ) = 0 then t else 0)
  let s : TruncatedWittVector p n L :=
    ∑ σ : L ≃ₐ[K] L, wittMap p n σ.toRingEquiv.toRingHom v
  have hs0 : s.coeff ⟨0, hn⟩ = 1 := by
    rw [truncatedWittConstantCoeff_sum p n _ hn]
    simp only [wittMap_coeff, v, TruncatedWittVector.coeff_mk, Fin.val_zero, if_pos]
    change ∑ σ : L ≃ₐ[K] L, σ t = 1
    rw [← trace_eq_sum_automorphisms t, ht, map_one]
  have hsunit : IsUnit s :=
    truncatedWitt_isUnit_of_coeff_zero_ne_zero p n s hn (by simp [hs0])
  obtain ⟨r, hr⟩ := hsunit.exists_right_inv
  let u : TruncatedWittVector p n L := r * v
  refine ⟨u, ?_⟩
  have hsfix (τ : L ≃ₐ[K] L) :
      wittMap p n τ.toRingEquiv.toRingHom s = s := by
    change wittMap p n τ.toRingEquiv.toRingHom
      (∑ σ : L ≃ₐ[K] L, wittMap p n σ.toRingEquiv.toRingHom v) = _
    rw [map_sum]
    have hreindex :
        ∑ σ : L ≃ₐ[K] L,
            wittMap p n (τ * σ).toRingEquiv.toRingHom v =
          ∑ σ : L ≃ₐ[K] L,
            wittMap p n σ.toRingEquiv.toRingHom v := by
      exact Fintype.sum_bijective (fun σ => τ * σ)
        (Group.mulLeft_bijective τ) _ _ (fun _ => rfl)
    have hcomp (σ : L ≃ₐ[K] L) :
        wittMap p n τ.toRingEquiv.toRingHom
            (wittMap p n σ.toRingEquiv.toRingHom v) =
          wittMap p n (τ * σ).toRingEquiv.toRingHom v := by
      apply TruncatedWittVector.ext
      intro i
      simp only [wittMap_coeff]
      rfl
    simp_rw [hcomp]
    exact hreindex
  have hrfix (τ : L ≃ₐ[K] L) :
      wittMap p n τ.toRingEquiv.toRingHom r = r := by
    apply hsunit.mul_left_cancel
    calc
      s * wittMap p n τ.toRingEquiv.toRingHom r =
          wittMap p n τ.toRingEquiv.toRingHom (s * r) := by
            rw [map_mul, hsfix]
      _ = 1 := by rw [hr, map_one]
      _ = s * r := hr.symm
  change ∑ σ : L ≃ₐ[K] L,
      wittMap p n σ.toRingEquiv.toRingHom (r * v) = 1
  simp_rw [map_mul, hrfix, ← Finset.mul_sum]
  change r * s = 1
  rw [mul_comm, hr]

private theorem wittHilbert90
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p] (hn : 0 < n)
    (f : (L ≃ₐ[K] L) → TruncatedWittVector p n L)
    (hf : ∀ σ τ, f (σ * τ) =
      wittMap p n σ.toRingEquiv.toRingHom (f τ) + f σ) :
    ∃ b : TruncatedWittVector p n L,
      ∀ σ, wittMap p n σ.toRingEquiv.toRingHom b - b = f σ := by
  classical
  obtain ⟨t, ht⟩ := wittTraceOne p n hn (K := K) (L := L)
  let b : TruncatedWittVector p n L :=
    -∑ τ : L ≃ₐ[K] L,
      f τ * wittMap p n τ.toRingEquiv.toRingHom t
  refine ⟨b, fun σ => ?_⟩
  have hreindex :
      ∑ τ : L ≃ₐ[K] L,
          f (σ * τ) * wittMap p n (σ * τ).toRingEquiv.toRingHom t =
        ∑ τ : L ≃ₐ[K] L,
          f τ * wittMap p n τ.toRingEquiv.toRingHom t := by
    exact Fintype.sum_bijective (fun τ => σ * τ)
      (Group.mulLeft_bijective σ) _ _ (fun _ => rfl)
  have hcomp (τ : L ≃ₐ[K] L) :
      wittMap p n σ.toRingEquiv.toRingHom
          (wittMap p n τ.toRingEquiv.toRingHom t) =
        wittMap p n (σ * τ).toRingEquiv.toRingHom t := by
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff]
    rfl
  have hsigmatrace :
      ∑ τ : L ≃ₐ[K] L,
        wittMap p n σ.toRingEquiv.toRingHom
          (wittMap p n τ.toRingEquiv.toRingHom t) = 1 := by
    simp_rw [hcomp]
    have hreindex_t :
        ∑ τ : L ≃ₐ[K] L,
            wittMap p n (σ * τ).toRingEquiv.toRingHom t =
          ∑ τ : L ≃ₐ[K] L,
            wittMap p n τ.toRingEquiv.toRingHom t := by
      exact Fintype.sum_bijective (fun τ => σ * τ)
        (Group.mulLeft_bijective σ) _ _ (fun _ => rfl)
    rw [hreindex_t]
    exact ht
  change wittMap p n σ.toRingEquiv.toRingHom
      (-∑ τ, f τ * wittMap p n τ.toRingEquiv.toRingHom t) -
      (-∑ τ, f τ * wittMap p n τ.toRingEquiv.toRingHom t) = f σ
  rw [map_neg, map_sum]
  simp_rw [map_mul]
  have hsigma (τ : L ≃ₐ[K] L) :
      wittMap p n σ.toRingEquiv.toRingHom (f τ) =
        f (σ * τ) - f σ :=
    eq_sub_of_add_eq (hf σ τ).symm
  simp_rw [hsigma, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsigmatrace, mul_one]
  simp_rw [hcomp]
  change -((∑ τ, f (σ * τ) *
    wittMap p n (σ * τ).toRingEquiv.toRingHom t) - f σ) -
    -(∑ τ, f τ * wittMap p n τ.toRingEquiv.toRingHom t) = f σ
  rw [hreindex]
  abel

private theorem wp_add_generic
    {E : Type*} [Field E] [CharP E p]
    (x y : TruncatedWittVector p n E) :
    wp p n E (x + y) = wp p n E x + wp p n E y := by
  unfold wp
  rw [map_add]
  abel

private theorem wittFiniteCharacterSurjective
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p] (hn : 0 < n)
    (χ : Additive (L ≃ₐ[K] L) →+
      TruncatedWittVector p n (ZMod p)) :
    ∃ (a : TruncatedWittVector p n K)
      (b : TruncatedWittVector p n L),
      wp p n L b = wittMap p n (algebraMap K L) a ∧
      ∀ σ : L ≃ₐ[K] L,
        wittMap p n σ.toRingEquiv.toRingHom b - b =
          wittMap p n (ZMod.castHom (dvd_refl p) L)
            (χ (Additive.ofMul σ)) := by
  classical
  let f : (L ≃ₐ[K] L) → TruncatedWittVector p n L :=
    fun σ => wittMap p n (ZMod.castHom (dvd_refl p) L)
      (χ (Additive.ofMul σ))
  have hfixed (σ : L ≃ₐ[K] L)
      (z : TruncatedWittVector p n (ZMod p)) :
      wittMap p n σ.toRingEquiv.toRingHom
        (wittMap p n (ZMod.castHom (dvd_refl p) L) z) =
        wittMap p n (ZMod.castHom (dvd_refl p) L) z := by
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff]
    exact RingHom.congr_fun (Subsingleton.elim
      (σ.toRingEquiv.toRingHom.comp (ZMod.castHom (dvd_refl p) L))
      (ZMod.castHom (dvd_refl p) L)) (z.coeff i)
  have hf : ∀ σ τ, f (σ * τ) =
      wittMap p n σ.toRingEquiv.toRingHom (f τ) + f σ := by
    intro σ τ
    change wittMap p n (ZMod.castHom (dvd_refl p) L)
        (χ (Additive.ofMul (σ * τ))) =
      wittMap p n σ.toRingEquiv.toRingHom
        (wittMap p n (ZMod.castHom (dvd_refl p) L)
          (χ (Additive.ofMul τ))) +
      wittMap p n (ZMod.castHom (dvd_refl p) L)
        (χ (Additive.ofMul σ))
    rw [hfixed]
    have hχ : χ (Additive.ofMul (σ * τ)) =
        χ (Additive.ofMul τ) + χ (Additive.ofMul σ) := by
      rw [show Additive.ofMul (σ * τ) =
        Additive.ofMul σ + Additive.ofMul τ from rfl, map_add]
      exact add_comm _ _
    rw [hχ, map_add]
  obtain ⟨b, hb⟩ := wittHilbert90 p n hn f hf
  have hwpfix (σ : L ≃ₐ[K] L) :
      wittMap p n σ.toRingEquiv.toRingHom (wp p n L b) = wp p n L b := by
    have hb' : wittMap p n σ.toRingEquiv.toRingHom b = b + f σ := by
      linear_combination hb σ
    change wittMap p n σ.toRingEquiv.toRingHom
      (wittMap p n (frobenius L p) b - b) = wp p n L b
    rw [wittMap_wp p n σ.toRingEquiv.toRingHom b, hb']
    change wp p n L (b + f σ) = wp p n L b
    have hfzero : wp p n L (f σ) = 0 := by
      change wp p n L
        (wittMap p n (ZMod.castHom (dvd_refl p) L)
          (χ (Additive.ofMul σ))) = 0
      unfold wp
      rw [← wittMap_wp]
      have hzero : wittMap p n (frobenius (ZMod p) p)
          (χ (Additive.ofMul σ)) =
          χ (Additive.ofMul σ) := by
        apply TruncatedWittVector.ext
        intro i
        simp only [wittMap_coeff, frobenius_def, ZMod.pow_card]
      rw [hzero, sub_self, map_zero]
    rw [wp_add_generic p n b (f σ), hfzero, add_zero]
  have hcoord (i : Fin n) :
      ∃ a : K, algebraMap K L a = (wp p n L b).coeff i := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      ((wp p n L b).coeff i)).mpr
    intro σ
    simpa only [wittMap_coeff] using
      congrArg (TruncatedWittVector.coeff i) (hwpfix σ)
  let a : TruncatedWittVector p n K :=
    TruncatedWittVector.mk p (fun i => Classical.choose (hcoord i))
  refine ⟨a, b, ?_, ?_⟩
  · apply TruncatedWittVector.ext
    intro i
    simpa only [wittMap_coeff, a, TruncatedWittVector.coeff_mk] using
      (Classical.choose_spec (hcoord i)).symm
  · intro σ
    exact hb σ

private noncomputable def finiteWittRadical
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p] :
    AddSubgroup (TruncatedWittVector p n K) where
  carrier := {a | ∃ b : TruncatedWittVector p n L,
    wp p n L b = wittMap p n (algebraMap K L) a}
  zero_mem' := ⟨0, by simp [wp]⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [wp_add_generic, hx, hy, map_add]
  neg_mem' := by
    rintro a ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    change wittMap p n (frobenius L p) (-x) - -x = _
    rw [map_neg, map_neg]
    have hneg : -(wittMap p n (frobenius L p) x) - -x =
        -(wp p n L x) := by
      unfold wp
      abel
    rw [hneg]
    rw [hx]

private theorem wpBase_range_le_finiteWittRadical
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p] :
    (wpBase p n K).range ≤ finiteWittRadical p n (K := K) (L := L) := by
  rintro a ⟨b, rfl⟩
  refine ⟨wittMap p n (algebraMap K L) b, ?_⟩
  exact (wittMap_wp p n (algebraMap K L) b).symm

private noncomputable def finiteChosenRoot
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p]
    (a : finiteWittRadical p n (K := K) (L := L)) :
    TruncatedWittVector p n L := Classical.choose a.property

private theorem finiteChosenRoot_spec
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p]
    (a : finiteWittRadical p n (K := K) (L := L)) :
    wp p n L (finiteChosenRoot p n a) =
      wittMap p n (algebraMap K L) a.1 :=
  Classical.choose_spec a.property

private noncomputable def finiteRootCharacter
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p]
    (a : finiteWittRadical p n (K := K) (L := L)) :
    Additive (L ≃ₐ[K] L) →+ muWp p n L :=
  rootCharacter p n K L (finiteChosenRoot p n a) a.1
    (finiteChosenRoot_spec p n a)

private noncomputable def finiteRootCharacterHom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] [CharP L p] :
    finiteWittRadical p n (K := K) (L := L) →+
      (Additive (L ≃ₐ[K] L) →+ muWp p n L) where
  toFun := finiteRootCharacter p n
  map_zero' := by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    dsimp only [finiteRootCharacter, AddMonoidHom.zero_apply]
    simp only [AddSubgroup.coe_zero]
    let α : TruncatedWittVector p n L := 0
    have hα : wp p n L α = wittMap p n (algebraMap K L) (0 : TruncatedWittVector p n K) := by
      simp [α, wp]
    rw [rootCharacter_eq_of_same_wp p n K L
      (finiteChosenRoot p n (0 : finiteWittRadical p n (K := K) (L := L)))
      α 0 (finiteChosenRoot_spec p n 0) hα]
    simp [rootCharacter, α]
  map_add' a b := by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    dsimp only [finiteRootCharacter, AddMonoidHom.add_apply]
    simp only [AddSubgroup.coe_add]
    let α := finiteChosenRoot p n a
    let β := finiteChosenRoot p n b
    have hα := finiteChosenRoot_spec p n a
    have hβ := finiteChosenRoot_spec p n b
    have hsum : wp p n L (α + β) =
        wittMap p n (algebraMap K L) (a.1 + b.1) := by
      rw [wp_add_generic, hα, hβ, map_add]
    rw [rootCharacter_eq_of_same_wp p n K L
      (finiteChosenRoot p n (a + b)) (α + β) (a.1 + b.1)
      (finiteChosenRoot_spec p n (a + b)) hsum]
    change wittMap p n σ.toMul.toRingEquiv.toRingHom (α + β) - (α + β) =
      (wittMap p n σ.toMul.toRingEquiv.toRingHom α - α) +
      (wittMap p n σ.toMul.toRingEquiv.toRingHom β - β)
    rw [map_add]
    abel

private theorem finiteRootCharacterHom_mem_ker_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p]
    (d : finiteWittRadical p n (K := K) (L := L)) :
    d ∈ (finiteRootCharacterHom p n (K := K) (L := L)).ker ↔
      d.1 ∈ (wpBase p n K).range := by
  constructor
  · intro hd
    let α := finiteChosenRoot p n d
    have hα := finiteChosenRoot_spec p n d
    have hfix (σ : L ≃ₐ[K] L) :
        wittMap p n σ.toRingEquiv.toRingHom α = α := by
      have hz : (finiteRootCharacterHom p n (K := K) (L := L)) d = 0 :=
        AddMonoidHom.mem_ker.mp hd
      have hzσ := DFunLike.congr_fun hz (Additive.ofMul σ)
      have hroot := congrArg Subtype.val hzσ
      change wittMap p n σ.toRingEquiv.toRingHom α - α = 0 at hroot
      exact sub_eq_zero.mp hroot
    have hcoeff (i : Fin n) : ∃ x : K, algebraMap K L x = α.coeff i := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L)
        (α.coeff i)).mpr
      intro σ
      simpa only [wittMap_coeff] using
        congrArg (TruncatedWittVector.coeff i) (hfix σ)
    let b : TruncatedWittVector p n K :=
      TruncatedWittVector.mk p (fun i => Classical.choose (hcoeff i))
    have hbα : wittMap p n (algebraMap K L) b = α := by
      apply TruncatedWittVector.ext
      intro i
      rw [wittMap_coeff]
      exact Classical.choose_spec (hcoeff i)
    refine ⟨b, ?_⟩
    apply wittMap_injective p n (algebraMap K L)
      (RingHom.injective (algebraMap K L))
    change wittMap p n (algebraMap K L)
        (wittMap p n (frobenius K p) b - b) =
      wittMap p n (algebraMap K L) d.1
    rw [wittMap_wp, hbα]
    exact hα
  · rintro ⟨b, hb⟩
    rw [AddMonoidHom.mem_ker]
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    let α := wittMap p n (algebraMap K L) b
    have hα : wp p n L α =
        wittMap p n (algebraMap K L) d.1 := by
      rw [← hb]
      exact (wittMap_wp p n (algebraMap K L) b).symm
    change ↑((finiteRootCharacter p n d) σ) =
      (0 : TruncatedWittVector p n L)
    rw [show finiteRootCharacter p n d =
      rootCharacter p n K L α d.1 hα from
        rootCharacter_eq_of_same_wp p n K L
          (finiteChosenRoot p n d) α d.1
          (finiteChosenRoot_spec p n d) hα]
    change wittMap p n σ.toMul.toRingEquiv.toRingHom α - α = 0
    rw [wittMap_fixes_base p n K L σ.toMul b, sub_self]

private theorem finiteRootCharacterHom_surjective
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p] (hn : 0 < n) :
    Function.Surjective
      (finiteRootCharacterHom p n (K := K) (L := L)) := by
  intro χ
  let χ' : Additive (L ≃ₐ[K] L) →+
      TruncatedWittVector p n (ZMod p) :=
    (constEquiv p n L).symm.toAddMonoidHom.comp χ
  obtain ⟨a, b, hb, hχ⟩ := wittFiniteCharacterSurjective p n hn χ'
  let d : finiteWittRadical p n (K := K) (L := L) := ⟨a, b, hb⟩
  refine ⟨d, ?_⟩
  apply AddMonoidHom.ext
  intro σ
  apply Subtype.ext
  have heq : finiteRootCharacter p n d =
      rootCharacter p n K L b a hb :=
    rootCharacter_eq_of_same_wp p n K L
      (finiteChosenRoot p n d) b a
      (finiteChosenRoot_spec p n d) hb
  rw [show (finiteRootCharacterHom p n (K := K) (L := L)) d =
      finiteRootCharacter p n d from rfl]
  rw [heq]
  change wittMap p n σ.toMul.toRingEquiv.toRingHom b - b = ↑(χ σ)
  simpa only [χ', AddMonoidHom.comp_apply] using
    (hχ σ.toMul).trans
      (congrArg Subtype.val ((constEquiv p n L).apply_symm_apply (χ σ)))

private noncomputable def finiteRadicalDuality
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CharP K p] [CharP L p] (hn : 0 < n) :
    (finiteWittRadical p n (K := K) (L := L) ⧸
      ((wpBase p n K).range.addSubgroupOf
        (finiteWittRadical p n (K := K) (L := L)))) ≃+
      (Additive (L ≃ₐ[K] L) →+ muWp p n L) := by
  let φ := finiteRootCharacterHom p n (K := K) (L := L)
  have hker : φ.ker =
      ((wpBase p n K).range.addSubgroupOf
        (finiteWittRadical p n (K := K) (L := L))) := by
    ext d
    exact finiteRootCharacterHom_mem_ker_iff p n d
  let e : φ.range ≃+ (Additive (L ≃ₐ[K] L) →+ muWp p n L) :=
    AddEquiv.ofBijective φ.range.subtype
      ⟨φ.range.subtype_injective, by
        intro χ
        obtain ⟨d, hd⟩ := finiteRootCharacterHom_surjective p n hn χ
        exact ⟨⟨χ, ⟨d, hd⟩⟩, rfl⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange φ).trans e)

private noncomputable def deltaCharacterHom
    (Δ : AddSubgroup (TruncatedWittVector p n k)) :
    Δ →+ (Additive (kbar ≃ₐ[k] kbar) →+ muWp p n kbar) :=
  (baseCharacterHom p n k kbar).comp Δ.subtype

private theorem deltaCharacterHom_ker_eq
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ) :
    (deltaCharacterHom p n k kbar Δ).ker =
      ((wpBase p n k).range.addSubgroupOf Δ) := by
  ext d
  exact baseCharacterHom_mem_ker_iff p n k kbar d.1

private noncomputable def deltaCharacterEmbedding
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ) :
    (Δ ⧸ ((wpBase p n k).range.addSubgroupOf Δ)) ≃+
      (deltaCharacterHom p n k kbar Δ).range := by
  exact (QuotientAddGroup.quotientAddEquivOfEq
    (deltaCharacterHom_ker_eq p n k kbar Δ hΔ).symm).trans
      (QuotientAddGroup.quotientKerEquivRange
        (deltaCharacterHom p n k kbar Δ))

private theorem delta_le_finiteWittRadical
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (L : IntermediateField k kbar)
    (hL : L = IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)) :
    Δ ≤ finiteWittRadical p n (K := k) (L := L) := by
  intro d hd
  let α := chosenRoot p n k kbar d
  have hα := chosenRoot_spec p n k kbar d
  have hcoord (i : Fin n) : α.coeff i ∈ L := by
    rw [hL]
    exact IntermediateField.subset_adjoin k _
      ⟨α, ⟨d, hd, hα⟩, i, rfl⟩
  let β : TruncatedWittVector p n L :=
    TruncatedWittVector.mk p (fun i => ⟨α.coeff i, hcoord i⟩)
  have hβα : wittMap p n (algebraMap L kbar) β = α := by
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff, β, TruncatedWittVector.coeff_mk]
    rfl
  refine ⟨β, ?_⟩
  apply wittMap_injective p n (algebraMap L kbar)
    (RingHom.injective (algebraMap L kbar))
  change wittMap p n (algebraMap L kbar)
    (wittMap p n (frobenius L p) β - β) = _
  rw [wittMap_wp, hβα]
  apply hα.trans
  apply TruncatedWittVector.ext
  intro i
  simp only [wittMap_coeff]
  rfl

private theorem finiteWittRadical_iff_fixers
    (L : IntermediateField k kbar)
    (d : TruncatedWittVector p n k) :
    d ∈ finiteWittRadical p n (K := k) (L := L) ↔
      ∀ σ : kbar ≃ₐ[k] kbar,
        (∀ x ∈ L, σ x = x) →
          (baseCharacter p n k kbar d) (Additive.ofMul σ) = 0 := by
  constructor
  · rintro ⟨β, hβ⟩ σ hfix
    let α := wittMap p n (algebraMap L kbar) β
    have hα : wp p n kbar α = wittMap p n (algebraMap k kbar) d := by
      change wittMap p n (frobenius kbar p) α - α = _
      rw [← wittMap_wp p n (algebraMap L kbar) β, ← wp, hβ]
      apply TruncatedWittVector.ext
      intro i
      simp only [wittMap_coeff]
      rfl
    rw [baseCharacter_eq_rootCharacter p n k kbar d α hα]
    apply Subtype.ext
    change wittMap p n σ.toRingEquiv.toRingHom α - α = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    rw [wittMap_coeff]
    simpa only [α, wittMap_coeff] using
      hfix _ (β.coeff i).property
  · intro hfix
    let α := chosenRoot p n k kbar d
    have hα := chosenRoot_spec p n k kbar d
    have hcoord (i : Fin n) : α.coeff i ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L,
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hz := congrArg Subtype.val
        (hfix σ ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ))
      change wittMap p n σ.toRingEquiv.toRingHom α - α = 0 at hz
      have heq := sub_eq_zero.mp hz
      simpa only [wittMap_coeff] using
        congrArg (TruncatedWittVector.coeff i) heq
    let β : TruncatedWittVector p n L :=
      TruncatedWittVector.mk p (fun i => ⟨α.coeff i, hcoord i⟩)
    have hβα : wittMap p n (algebraMap L kbar) β = α := by
      apply TruncatedWittVector.ext
      intro i
      simp only [wittMap_coeff, β, TruncatedWittVector.coeff_mk]
      rfl
    refine ⟨β, ?_⟩
    apply wittMap_injective p n (algebraMap L kbar)
      (RingHom.injective (algebraMap L kbar))
    change wittMap p n (algebraMap L kbar)
      (wittMap p n (frobenius L p) β - β) = _
    rw [wittMap_wp, hβα]
    apply hα.trans
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff]
    rfl

private theorem finiteDelta_characters_separate
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (L : IntermediateField k kbar)
    (hL : L = IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ))
    [FiniteDimensional k L]
    (σ : L ≃ₐ[k] L)
    (hσ : ∀ d : Δ,
      (finiteRootCharacterHom p n (K := k) (L := L))
        ⟨d.1, (delta_le_finiteWittRadical p n k kbar Δ L hL) d.2⟩
        (Additive.ofMul σ) = 0) : σ = 1 := by
  letI : IsGalois k L :=
    hL.symm ▸ wpPreimageField_isGalois p n k kbar Δ
  obtain ⟨σbar, hbar⟩ := AlgEquiv.restrictNormalHom_surjective kbar σ
  have hchar : ∀ d ∈ Δ,
      (baseCharacter p n k kbar d) (Additive.ofMul σbar) = 0 := by
    intro d hd
    let r : finiteWittRadical p n (K := k) (L := L) :=
      ⟨d, (delta_le_finiteWittRadical p n k kbar Δ L hL) hd⟩
    let β := finiteChosenRoot p n r
    let α := wittMap p n (algebraMap L kbar) β
    have hα : wp p n kbar α =
        wittMap p n (algebraMap k kbar) d := by
      change wittMap p n (frobenius kbar p) α - α = _
      rw [← wittMap_wp p n (algebraMap L kbar) β,
        ← wp, finiteChosenRoot_spec p n r]
      apply TruncatedWittVector.ext
      intro i
      simp only [wittMap_coeff]
      rfl
    rw [baseCharacter_eq_rootCharacter p n k kbar d α hα]
    apply Subtype.ext
    change wittMap p n σbar.toRingEquiv.toRingHom α - α = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    have hz := congrArg Subtype.val (hσ ⟨d, hd⟩)
    change wittMap p n σ.toRingEquiv.toRingHom β - β = 0 at hz
    have hβ := congrArg (TruncatedWittVector.coeff i) (sub_eq_zero.mp hz)
    rw [← hbar] at hβ
    simpa [α, wittMap_coeff, AlgEquiv.restrictNormalHom_apply] using
      congrArg Subtype.val hβ
  have hfix := (fixes_wpPreimageField_iff p n k kbar Δ σbar).mpr hchar
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hx := hfix x.1 (hL ▸ x.2)
  simpa only [← hbar, AlgEquiv.restrictNormalHom_apply] using hx

private theorem finiteDelta_eq_finiteWittRadical
    (hn : 1 ≤ n)
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ)
    (L : IntermediateField k kbar)
    (hL : L = IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ))
    [FiniteDimensional k L] :
    Δ = finiteWittRadical p n (K := k) (L := L) := by
  classical
  letI : IsGalois k L :=
    hL.symm ▸ wpPreimageField_isGalois p n k kbar Δ
  have hcomm : ∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ :=
    hL.symm ▸ wpPreimageField_galois_commutative p n k kbar Δ
  have hpow : ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1 :=
    hL.symm ▸ wpPreimageField_galois_exponent p n k kbar Δ
  letI : CommGroup (L ≃ₐ[k] L) :=
    { (inferInstance : Group (L ≃ₐ[k] L)) with mul_comm := hcomm }
  have hle := delta_le_finiteWittRadical p n k kbar Δ L hL
  let f : Δ →+ (Additive (L ≃ₐ[k] L) →+ muWp p n L) :=
    (finiteRootCharacterHom p n (K := k) (L := L)).comp
      (AddSubgroup.inclusion hle)
  have hsep : ∀ g : Additive (L ≃ₐ[k] L), g ≠ 0 →
      ∃ χ : f.range, χ.1 g ≠ 0 := by
    intro g hg
    by_contra h
    have hz (d : Δ) : f d g = 0 := by
      by_contra hne
      exact h ⟨⟨f d, ⟨d, rfl⟩⟩, hne⟩
    have hσ := finiteDelta_characters_separate p n k kbar Δ L hL g.toMul
      (by intro d; exact hz d)
    exact hg (show g = 0 by change g.toMul = 1; exact hσ)
  let e : muWp p n L ≃+ ZMod (p ^ n) :=
    (constEquiv p n L).symm.trans
      (TruncatedWittVector.zmodEquivTrunc p n).symm.toAddEquiv
  have hG (g : Additive (L ≃ₐ[k] L)) : (p ^ n) • g = 0 := by
    change g.toMul ^ (p ^ n) = 1
    exact hpow g.toMul
  have hC : f.range = ⊤ :=
    NT0295DoubleAnnihilator.separating_character_subgroup_eq_top_of_equiv_zmod
      (p ^ n) e hG f.range hsep
  have hsurj : Function.Surjective f := by
    intro χ
    have hχ : χ ∈ f.range := by rw [hC]; trivial
    exact hχ
  apply le_antisymm hle
  intro d hd
  obtain ⟨x, hx⟩ := hsurj
    ((finiteRootCharacterHom p n (K := k) (L := L)) ⟨d, hd⟩)
  have hker : (⟨d, hd⟩ : finiteWittRadical p n (K := k) (L := L)) -
      (AddSubgroup.inclusion hle x) ∈
        (finiteRootCharacterHom p n (K := k) (L := L)).ker := by
    rw [AddMonoidHom.mem_ker, map_sub]
    change (finiteRootCharacterHom p n (K := k) (L := L)) ⟨d, hd⟩ - f x = 0
    rw [hx, sub_self]
  have hdiff : d - x.1 ∈ (wpBase p n k).range :=
    (finiteRootCharacterHom_mem_ker_iff p n _).mp hker
  rw [← sub_add_cancel d x.1]
  exact Δ.add_mem (hΔ hdiff) x.2

private theorem wpPreimageField_le_of_le_radical
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (F : IntermediateField k kbar)
    (hΔ : Δ ≤ finiteWittRadical p n (K := k) (L := F)) :
    IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ) ≤ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  apply (IntermediateField.le_iff_le F.fixingSubgroup _).mpr
  intro σ hσ
  have hfix : ∀ x ∈ F, σ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ
  apply (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
  apply (fixes_wpPreimageField_iff p n k kbar Δ σ).mpr
  intro d hd
  exact (finiteWittRadical_iff_fixers p n k kbar F d).mp (hΔ hd) σ hfix

private theorem radical_wpPreimageField_le
    (hn : 1 ≤ n)
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ) :
    finiteWittRadical p n (K := k)
      (L := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)) ≤ Δ := by
  classical
  let L := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)
  intro d hd
  obtain ⟨β, hβ⟩ := hd
  have hsupport (i : Fin n) : ∃ T : Finset kbar,
      (T : Set kbar) ⊆ wpPreimageCoords p n k kbar Δ ∧
      ((β.coeff i : L) : kbar) ∈ IntermediateField.adjoin k (T : Set kbar) :=
    IntermediateField.exists_finset_of_mem_adjoin (β.coeff i).property
  choose Ti hTi hβTi using hsupport
  let T : Finset kbar := Finset.univ.biUnion Ti
  have hTS : (T : Set kbar) ⊆ wpPreimageCoords p n k kbar Δ := by
    intro t ht
    simp only [T, Finset.mem_coe, Finset.mem_biUnion] at ht
    obtain ⟨i, _, hti⟩ := ht
    exact hTi i (Finset.mem_coe.mpr hti)
  have hβT (i : Fin n) : ((β.coeff i : L) : kbar) ∈
      IntermediateField.adjoin k (T : Set kbar) := by
    apply (IntermediateField.adjoin_le_iff.mpr ?_) (hβTi i)
    intro t ht
    exact IntermediateField.subset_adjoin k _
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_coe.mp ht⟩))
  have hTdata : ∀ t : T,
      ∃ (α : TruncatedWittVector p n kbar)
        (a : TruncatedWittVector p n k) (i : Fin n),
        a ∈ Δ ∧ wp p n kbar α = wittMap p n (algebraMap k kbar) a ∧
          α.coeff i = t.1 := by
    intro t
    have ht : t.1 ∈ wpPreimageCoords p n k kbar Δ := hTS t.2
    obtain ⟨α, ⟨a, ha, hα⟩, i, hi⟩ := ht
    exact ⟨α, a, i, ha, hα, hi⟩
  choose α a idx ha hα hcoord using hTdata
  let S : Finset kbar :=
    (Finset.univ.image (fun i : Fin n => ((β.coeff i : L) : kbar))) ∪
      (Finset.univ.biUnion (fun t : T =>
        Finset.univ.image (fun i : Fin n => (α t).coeff i)))
  have hSL : (S : Set kbar) ⊆ L := by
    intro x hx
    simp only [S, Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (β.coeff i).property
    · obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxt
      exact IntermediateField.subset_adjoin k _
        ⟨α t, ⟨a t, ha t, hα t⟩, i, rfl⟩
  let F := FiniteGaloisIntermediateField.adjoin k (S : Set kbar)
  letI : IsGalois k L := wpPreimageField_isGalois p n k kbar Δ
  have hFL : F.toIntermediateField ≤ L := by
    change IntermediateField.normalClosure k
      (IntermediateField.adjoin k (S : Set kbar)) kbar ≤ L
    rw [IntermediateField.normalClosure_le_iff_of_normal]
    exact IntermediateField.adjoin_le_iff.mpr hSL
  have hβF (i : Fin n) : ((β.coeff i : L) : kbar) ∈ F.toIntermediateField := by
    exact FiniteGaloisIntermediateField.subset_adjoin k (S : Set kbar)
      (Finset.mem_coe.mpr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
  have hαF (t : T) (i : Fin n) : (α t).coeff i ∈ F.toIntermediateField := by
    exact FiniteGaloisIntermediateField.subset_adjoin k (S : Set kbar)
      (Finset.mem_coe.mpr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ t,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))))
  let Δ₀ : AddSubgroup (TruncatedWittVector p n k) :=
    (wpBase p n k).range ⊔ AddSubgroup.closure (Set.range a)
  have hΔ₀ : Δ₀ ≤ Δ := by
    apply sup_le hΔ
    apply (AddSubgroup.closure_le Δ).mpr
    rintro x ⟨t, rfl⟩
    exact ha t
  have hwp₀ : (wpBase p n k).range ≤ Δ₀ := le_sup_left
  let E := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ₀)
  have hΔ₀F : Δ₀ ≤ finiteWittRadical p n (K := k) (L := F.toIntermediateField) := by
    apply sup_le
    · exact wpBase_range_le_finiteWittRadical p n (K := k) (L := F.toIntermediateField)
    · apply (AddSubgroup.closure_le
        (finiteWittRadical p n (K := k) (L := F.toIntermediateField))).mpr
      rintro x ⟨t, rfl⟩
      let γ : TruncatedWittVector p n F.toIntermediateField :=
        TruncatedWittVector.mk p (fun i => ⟨(α t).coeff i, hαF t i⟩)
      refine ⟨γ, ?_⟩
      apply wittMap_injective p n
        (algebraMap F.toIntermediateField kbar)
        (RingHom.injective (algebraMap F.toIntermediateField kbar))
      change wittMap p n (algebraMap F.toIntermediateField kbar)
        (wittMap p n (frobenius F.toIntermediateField p) γ - γ) = _
      rw [wittMap_wp]
      have hγ : wittMap p n (algebraMap F.toIntermediateField kbar) γ = α t := by
        apply TruncatedWittVector.ext
        intro i
        simp only [wittMap_coeff, γ, TruncatedWittVector.coeff_mk]
        rfl
      rw [hγ, ← wp, hα t]
      apply TruncatedWittVector.ext
      intro i
      simp only [wittMap_coeff]
      rfl
  have hEF : E ≤ F.toIntermediateField :=
    wpPreimageField_le_of_le_radical p n k kbar Δ₀ F.toIntermediateField hΔ₀F
  letI : FiniteDimensional k E :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion hEF).toLinearMap
      (IntermediateField.inclusion hEF).injective
  have hTE (t : T) : t.1 ∈ E := by
    rw [← hcoord t]
    exact IntermediateField.subset_adjoin k _
      ⟨α t, ⟨a t, by
        exact (le_sup_right : AddSubgroup.closure (Set.range a) ≤ Δ₀)
          (AddSubgroup.subset_closure ⟨t, rfl⟩), hα t⟩,
        idx t, rfl⟩
  have hβE (i : Fin n) : ((β.coeff i : L) : kbar) ∈ E := by
    apply (IntermediateField.adjoin_le_iff.mpr ?_) (hβT i)
    intro t ht
    exact hTE ⟨t, Finset.mem_coe.mp ht⟩
  let βE : TruncatedWittVector p n E :=
    TruncatedWittVector.mk p (fun i => ⟨((β.coeff i : L) : kbar), hβE i⟩)
  have hβEeq : wittMap p n (algebraMap E kbar) βE =
      wittMap p n (algebraMap L kbar) β := by
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff, βE, TruncatedWittVector.coeff_mk]
    rfl
  have hdE : d ∈ finiteWittRadical p n (K := k) (L := E) := by
    refine ⟨βE, ?_⟩
    apply wittMap_injective p n (algebraMap E kbar)
      (RingHom.injective (algebraMap E kbar))
    change wittMap p n (algebraMap E kbar)
      (wittMap p n (frobenius E p) βE - βE) = _
    rw [wittMap_wp, hβEeq, ← wittMap_wp, ← wp, hβ]
    apply TruncatedWittVector.ext
    intro i
    simp only [wittMap_coeff]
    rfl
  have heq := finiteDelta_eq_finiteWittRadical p n k kbar hn Δ₀ hwp₀ E rfl
  exact hΔ₀ (heq.symm ▸ hdE)


private theorem finiteWittRadical_generates_field
    (hn : 1 ≤ n)
    (L : IntermediateField k kbar) [FiniteDimensional k L]
    [IsGalois k L]
    (hcomm : ∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ)
    (hpow : ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1) :
    L = IntermediateField.adjoin k
      (wpPreimageCoords p n k kbar
        (finiteWittRadical p n (K := k) (L := L))) := by
  let Δ := finiteWittRadical p n (K := k) (L := L)
  let M := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)
  apply NT0295DoubleAnnihilator.intermediateField_eq_of_same_absolute_fixers
  intro σ
  constructor
  · intro hfix
    apply (fixes_wpPreimageField_iff p n k kbar Δ σ).mpr
    intro d hd
    exact (finiteWittRadical_iff_fixers p n k kbar L d).mp hd σ hfix
  · intro hfix
    have hzero : ∀ d ∈ Δ,
        (baseCharacter p n k kbar d) (Additive.ofMul σ) = 0 :=
      (fixes_wpPreimageField_iff p n k kbar Δ σ).mp hfix
    let τ := AlgEquiv.restrictNormalHom L σ
    have hτ : τ = 1 := by
      by_contra hne
      letI : CommGroup (L ≃ₐ[k] L) :=
        { (inferInstance : Group (L ≃ₐ[k] L)) with mul_comm := hcomm }
      let e : muWp p n L ≃+ ZMod (p ^ n) :=
        (constEquiv p n L).symm.trans
          (TruncatedWittVector.zmodEquivTrunc p n).symm.toAddEquiv
      have hG (g : Additive (L ≃ₐ[k] L)) : (p ^ n) • g = 0 := by
        change g.toMul ^ (p ^ n) = 1
        exact hpow g.toMul
      obtain ⟨χ, hχ⟩ :=
        NT0295DoubleAnnihilator.exists_addHom_ne_zero_of_equiv_zmod
          (p ^ n) e hG (show (Additive.ofMul τ) ≠ 0 by exact hne)
      obtain ⟨d, hdχ⟩ := finiteRootCharacterHom_surjective p n
        (K := k) (L := L) hn χ
      let β := finiteChosenRoot p n d
      let α := wittMap p n (algebraMap L kbar) β
      have hα : wp p n kbar α =
          wittMap p n (algebraMap k kbar) d.1 := by
        change wittMap p n (frobenius kbar p) α - α = _
        rw [← wittMap_wp p n (algebraMap L kbar) β,
          ← wp, finiteChosenRoot_spec p n d]
        apply TruncatedWittVector.ext
        intro i
        simp only [wittMap_coeff]
        rfl
      have hz := congrArg Subtype.val (hzero d.1 d.2)
      rw [baseCharacter_eq_rootCharacter p n k kbar d.1 α hα] at hz
      change wittMap p n σ.toRingEquiv.toRingHom α - α = 0 at hz
      have hfixα := sub_eq_zero.mp hz
      have hfixβ : wittMap p n τ.toRingEquiv.toRingHom β = β := by
        apply TruncatedWittVector.ext
        intro i
        apply (algebraMap L kbar).injective
        have hcoord := congrArg (TruncatedWittVector.coeff i) hfixα
        calc
          (algebraMap L kbar)
              ((wittMap p n τ.toRingEquiv.toRingHom β).coeff i) =
              σ ((algebraMap L kbar) (β.coeff i)) := by
                simpa only [wittMap_coeff, τ] using
                  AlgEquiv.restrictNormalHom_apply L σ (β.coeff i)
          _ = (algebraMap L kbar) (β.coeff i) := by
                simpa only [wittMap_coeff, α] using hcoord
      have hχzero : χ (Additive.ofMul τ) = 0 := by
        rw [← hdχ]
        apply Subtype.ext
        change wittMap p n τ.toRingEquiv.toRingHom β - β = 0
        rw [hfixβ, sub_self]
      exact hχ hχzero
    intro x hx
    have h := DFunLike.congr_fun hτ (⟨x, hx⟩ : L)
    simpa only [τ, AlgEquiv.restrictNormalHom_apply,
      AlgEquiv.one_apply] using congrArg Subtype.val h

private theorem radical_monotone_intermediate
    (F L : IntermediateField k kbar) (hFL : F ≤ L) :
    finiteWittRadical p n (K := k) (L := F) ≤
      finiteWittRadical p n (K := k) (L := L) := by
  intro d hd
  apply (finiteWittRadical_iff_fixers p n k kbar L d).mpr
  intro σ hfixL
  apply (finiteWittRadical_iff_fixers p n k kbar F d).mp hd σ
  intro x hx
  exact hfixL x (hFL hx)

private theorem wpPreimageCoords_mono
    {Δ Γ : AddSubgroup (TruncatedWittVector p n k)} (h : Δ ≤ Γ) :
    wpPreimageCoords p n k kbar Δ ⊆
      wpPreimageCoords p n k kbar Γ := by
  rintro x ⟨α, ⟨d, hd, hα⟩, i, hi⟩
  exact ⟨α, ⟨d, h hd, hα⟩, i, hi⟩

private theorem wittRadical_generates_field
    (hn : 1 ≤ n)
    (L : IntermediateField k kbar) [IsGalois k L]
    (hcomm : ∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ)
    (hpow : ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1) :
    L = IntermediateField.adjoin k
      (wpPreimageCoords p n k kbar
        (finiteWittRadical p n (K := k) (L := L))) := by
  let Δ := finiteWittRadical p n (K := k) (L := L)
  let M := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ)
  have hML : M ≤ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M,
      ← InfiniteGalois.fixedField_fixingSubgroup L]
    apply IntermediateField.fixedField_le
    intro σ hσ
    apply (IntermediateField.mem_fixingSubgroup_iff M σ).mpr
    apply (fixes_wpPreimageField_iff p n k kbar Δ σ).mpr
    intro d hd
    exact (finiteWittRadical_iff_fixers p n k kbar L d).mp hd σ
      ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ)
  apply le_antisymm ?_ hML
  apply NT0295InfiniteCorrespondence.le_of_finiteGalois_subfields_le L M
  intro F hFL
  have hcommF := NT0295InfiniteCorrespondence.finiteGalois_subfield_commutative
    L F hFL hcomm
  have hpowF := NT0295InfiniteCorrespondence.finiteGalois_subfield_exponent
    L F hFL (p ^ n) hpow
  rw [finiteWittRadical_generates_field p n k kbar hn F hcommF hpowF]
  exact IntermediateField.adjoin_le_iff.mpr
    (fun x hx => IntermediateField.subset_adjoin k _
      (wpPreimageCoords_mono p n k kbar
        (radical_monotone_intermediate p n k kbar F L hFL) hx))

/-- **Neukirch IV.§3, Exercise 3, third claim** (p. 283).
"Discuss the corresponding Kummer theory for the abelian extensions of exponent `pⁿ`."

Main Kummer correspondence (the analogue of theorem (3.3) for the operator `℘` on
`A = W_n(k̄)`, `A_k = W_n(k)`): the assignment `Δ ↦ L = k(℘⁻¹(Δ))` is a 1-1
correspondence between the subgroups `Δ` with `℘W_n(k) ⊆ Δ ⊆ W_n(k)` and the
abelian extensions `L|k` of exponent `pⁿ` inside `k̄` (Galois extensions with
abelian Galois group killed by `pⁿ`). -/
theorem statement_c (hn : 1 ≤ n) :
    ∃ e : {Δ : AddSubgroup (TruncatedWittVector p n k) // (wpBase p n k).range ≤ Δ} ≃
          {L : IntermediateField k kbar //
            IsGalois k L ∧ (∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ) ∧
            ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1},
      ∀ Δ, (e Δ : IntermediateField k kbar) =
        IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ.1) := by
  let f : {Δ : AddSubgroup (TruncatedWittVector p n k) //
      (wpBase p n k).range ≤ Δ} →
      {L : IntermediateField k kbar //
        IsGalois k L ∧ (∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ) ∧
          ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1} := fun Δ =>
    ⟨IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ.1),
      wpPreimageField_isGalois p n k kbar Δ.1,
      wpPreimageField_galois_commutative p n k kbar Δ.1,
      wpPreimageField_galois_exponent p n k kbar Δ.1⟩
  let g : {L : IntermediateField k kbar //
      IsGalois k L ∧ (∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ) ∧
        ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1} →
      {Δ : AddSubgroup (TruncatedWittVector p n k) //
        (wpBase p n k).range ≤ Δ} := fun L =>
    ⟨finiteWittRadical p n (K := k) (L := L.1),
      wpBase_range_le_finiteWittRadical p n (K := k) (L := L.1)⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro Δ
    apply Subtype.ext
    change finiteWittRadical p n (K := k)
      (L := IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ.1)) = Δ.1
    apply le_antisymm
    · exact radical_wpPreimageField_le p n k kbar hn Δ.1 Δ.2
    · exact delta_le_finiteWittRadical p n k kbar Δ.1 _ rfl
  · intro L
    apply Subtype.ext
    letI : IsGalois k L.1 := L.2.1
    exact (wittRadical_generates_field p n k kbar hn L.1
      L.2.2.1 L.2.2.2).symm
  · intro Δ
    rfl

/-- **Neukirch IV.§3, Exercise 3, Kummer duality** (p. 283, "discuss …"; the analogue
of the second half of theorem (3.3)).
If `Δ` (with `℘W_n(k) ⊆ Δ ⊆ W_n(k)`) and `L = k(℘⁻¹(Δ))` correspond to each other
under `statement_c`, and `L|k` is finite, then there is a canonical isomorphism
`Δ/℘W_n(k) ≅ Hom(G(L|k), μ_℘)`, `a mod ℘W_n(k) ↦ χ_a`, where `χ_a(σ) = σα - α` for
any `α ∈ ℘⁻¹(a)`.  (For infinite `L|k` the right-hand side would consist of the
*continuous* homomorphisms — book, Remark 1, p. 280; we state the finite-degree
case, where every homomorphism is continuous.  The isomorphism is stated in
existence form; the canonical map is the character map just described.) -/
theorem statement_d (hn : 1 ≤ n)
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ)
    (L : IntermediateField k kbar)
    (hL : L = IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ))
    [FiniteDimensional k L] :
    Nonempty ((↥Δ ⧸ ((wpBase p n k).range.addSubgroupOf Δ)) ≃+
      (Additive (L ≃ₐ[k] L) →+ (muWp p n kbar))) := by
  letI : IsGalois k L :=
    hL.symm ▸ wpPreimageField_isGalois p n k kbar Δ
  let eμ : muWp p n L ≃+ muWp p n kbar :=
    (constEquiv p n L).symm.trans (constEquiv p n kbar)
  let eHom : (Additive (L ≃ₐ[k] L) →+ muWp p n L) ≃+
      (Additive (L ≃ₐ[k] L) →+ muWp p n kbar) := {
    toFun χ := (eμ.toAddMonoidHom).comp χ
    invFun χ := (eμ.symm.toAddMonoidHom).comp χ
    left_inv χ := by
      apply AddMonoidHom.ext
      intro σ
      exact eμ.symm_apply_apply (χ σ)
    right_inv χ := by
      apply AddMonoidHom.ext
      intro σ
      exact eμ.apply_symm_apply (χ σ)
    map_add' χ ψ := by
      apply AddMonoidHom.ext
      intro σ
      exact eμ.map_add (χ σ) (ψ σ)
  }
  rw [finiteDelta_eq_finiteWittRadical p n k kbar hn Δ hΔ L hL]
  exact ⟨(finiteRadicalDuality p n (K := k) (L := L)
    (Nat.lt_of_succ_le hn)).trans eHom⟩

end IV_3_ex3

end Sec3

end Neukirch_ANT_IV_3_Ex3

#print axioms Neukirch_ANT_IV_3_Ex3.Sec3.IV_3_ex3.statement_a
#print axioms Neukirch_ANT_IV_3_Ex3.Sec3.IV_3_ex3.statement_b
#print axioms Neukirch_ANT_IV_3_Ex3.Sec3.IV_3_ex3.statement_c
#print axioms Neukirch_ANT_IV_3_Ex3.Sec3.IV_3_ex3.statement_d
