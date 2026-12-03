import Mathlib

/-! Actual norm-compatible families over closed subgroups and predicates
for induced class field theory and its Frobenius normalization. -/

namespace LeanNTBench.ClassField.InfiniteNormModule
open scoped BigOperators
universe u v

instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ` as `∏_p ℤ_p` (see `IV_6_ex1.ZHatModel`). -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `A_K = A^{G_K}` (see `IV_6_ex1.fixedSub`). -/
def fixedSub (U : Subgroup G) : Subgroup A where
  carrier := {a : A | ∀ σ ∈ U, σ • a = a}
  one_mem' := fun σ _ => smul_one σ
  mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
  inv_mem' := fun {a} ha σ hσ => by rw [smul_inv', ha σ hσ]

/-- The norm `N_{L|K}` (see `IV_6_ex1.transNorm`). -/
noncomputable def transNorm (U V : Subgroup G) (a : A) : A :=
  ∏ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : ↥U) : G) • a

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem transNorm_one (U V : Subgroup G) : transNorm G A U V 1 = 1 := by
  unfold transNorm
  simp only [smul_one]
  exact finprod_one

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem transNorm_mul (U V : Subgroup G) [Finite (↥U ⧸ V.subgroupOf U)] (a b : A) :
    transNorm G A U V (a * b) = transNorm G A U V a * transNorm G A U V b := by
  unfold transNorm
  calc (∏ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : ↥U) : G) • (a * b))
      = ∏ᶠ c : ↥U ⧸ V.subgroupOf U, (((c.out : ↥U) : G) • a) * (((c.out : ↥U) : G) • b) :=
        finprod_congr fun c => smul_mul' _ _ _
    _ = _ := finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem transNorm_inv (U V : Subgroup G) (a : A) :
    transNorm G A U V a⁻¹ = (transNorm G A U V a)⁻¹ := by
  unfold transNorm
  rw [← finprod_inv_distrib]
  exact finprod_congr fun c => smul_inv' _ _

/-- The norm group `N_{L|K}A_L` (see `IV_6_ex1.normGroup`). -/
noncomputable def normGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure (transNorm G A U V '' (fixedSub G A V : Set A))

/-- The augmentation subgroup `I_{G(L|K)}A_L` (see `IV_6_ex1.augGroup`). -/
def augGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure {x : A | ∃ σ ∈ U, ∃ a ∈ fixedSub G A V, x = (σ • a) * a⁻¹}

/-- `f_K = (d(G) : d(G_K))` (see `IV_6_ex1.dIndex`). -/
noncomputable def dIndex (d : G → ZHatModel) (U : Subgroup G) : ℕ :=
  (AddSubgroup.closure (d '' (U : Set G))).index

/-- Henselian valuation with respect to `d` (see `IV_6_ex1.IsHenselian`). -/
noncomputable def IsHenselian (d : G → ZHatModel) (v : A → ZHatModel) : Prop :=
  (∀ m : ℤ, ∃ a ∈ fixedSub G A (⊤ : Subgroup G), v a = (m : ZHatModel)) ∧
  (∀ n : ℕ, 0 < n →
    (∀ a ∈ fixedSub G A (⊤ : Subgroup G), ∃ (m : ℤ) (b : A),
        b ∈ fixedSub G A (⊤ : Subgroup G) ∧ v a = (m : ZHatModel) + n • v b) ∧
    (∀ (m : ℤ) (b : A), b ∈ fixedSub G A (⊤ : Subgroup G) →
        (m : ZHatModel) = n • v b → (n : ℤ) ∣ m)) ∧
  (∀ U : Subgroup G, IsOpen (U : Set G) →
    v '' (transNorm G A ⊤ U '' (fixedSub G A U : Set A)) =
      (fun z : ZHatModel => dIndex G d U • z) '' (v '' (fixedSub G A (⊤ : Subgroup G) : Set A)))

/-- The class field axiom (see `IV_6_ex1.ClassFieldAxiom`). -/
noncomputable def ClassFieldAxiom : Prop :=
  ∀ U V : Subgroup G, IsOpen (U : Set G) → IsOpen (V : Set G) → V ≤ U →
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) →
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index = (V.subgroupOf U).index ∧
    (∀ a ∈ fixedSub G A V, (transNorm G A U V a = 1 ↔ a ∈ augGroup G A U V))

/-- The index set of finite levels of a (possibly infinite) extension `K|k`
with `G_K = H`: the open subgroups `U ⊇ H` (the finite subextensions
`K_α|k` of `K|k`). -/
def Lev (H : Subgroup G) : Type _ := {U : Subgroup G // IsOpen (U : Set G) ∧ H ≤ U}

/-- `Â_K = varprojlim A_{K_α}`: the subgroup of `∏_α A_{K_α}` of families
`s = (s_U)_U`, indexed by the finite levels `U ∈ Lev H` of `K` (`H = G_K`),
with `s_U ∈ A_{K_U}` and `N_{K_V|K_U}(s_V) = s_U` for `V ≤ U` — the
projective limit over the finite subextensions of `K|k` with respect to the
norm maps, exactly as in the exercise. -/
noncomputable def AHatSub (H : Subgroup G) : Subgroup (∀ _ : Lev G H, A) where
  carrier := {s | (∀ U : Lev G H, s U ∈ fixedSub G A U.1) ∧
    ∀ (U V : Lev G H), V.1 ≤ U.1 → transNorm G A U.1 V.1 (s V) = s U}
  one_mem' := by
    refine ⟨fun U => (fixedSub G A U.1).one_mem, fun U V h => ?_⟩
    show transNorm G A U.1 V.1 1 = 1
    exact transNorm_one G A U.1 V.1
  mul_mem' := by
    rintro s t ⟨hs1, hs2⟩ ⟨ht1, ht2⟩
    refine ⟨fun U => (fixedSub G A U.1).mul_mem (hs1 U) (ht1 U), fun U V h => ?_⟩
    have : Finite (↥U.1 ⧸ V.1.subgroupOf U.1) :=
      Subgroup.quotient_finite_of_isOpen' U.1 (V.1.subgroupOf U.1) U.2.1
        (Subgroup.subgroupOf_isOpen U.1 V.1 V.2.1)
    show transNorm G A U.1 V.1 (s V * t V) = s U * t U
    rw [transNorm_mul, hs2 U V h, ht2 U V h]
  inv_mem' := by
    rintro s ⟨hs1, hs2⟩
    refine ⟨fun U => (fixedSub G A U.1).inv_mem (hs1 U), fun U V h => ?_⟩
    show transNorm G A U.1 V.1 (s V)⁻¹ = (s U)⁻¹
    rw [transNorm_inv, hs2 U V h]

/-- The norm map `N_{L|K} : Â_L → Â_K` for an arbitrary (finite or infinite)
extension `L|K` (`H_L ≤ H_K` closed): since every finite level of `K` is also
a finite level of `L`, the projective-limit norm is the *restriction* of a
norm-compatible family to the levels over `K`.  (At each finite level `U` of
`K` it computes `N_{L_V|K_U}(s_V)` for every level `V ≤ U` of `L`, by
norm-compatibility; see `statement_a`.) -/
noncomputable def hatNorm (HL HK : Subgroup G) (h : HL ≤ HK) :
    ↥(AHatSub G A HL) →* ↥(AHatSub G A HK) where
  toFun s := ⟨fun U => s.1 ⟨U.1, U.2.1, h.trans U.2.2⟩, by
    obtain ⟨hs1, hs2⟩ := s.2
    exact ⟨fun U => hs1 ⟨U.1, U.2.1, h.trans U.2.2⟩,
      fun U V hVU => hs2 ⟨U.1, U.2.1, h.trans U.2.2⟩ ⟨V.1, V.2.1, h.trans V.2.2⟩ hVU⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of norm-compatible families is induced by the actual inclusions
of finite fixed groups. The pairs of finite levels here have compositum L
with K and retain the degree of L/K; at such levels inclusion is the identity
on their underlying elements of A. This only specifies a proposed map. -/
def IsCompletedInclusion (HK HL : Subgroup G)
    (i : AHatSub G A HK →* AHatSub G A HL) : Prop :=
  ∀ (U : Lev G HK) (V : Lev G HL), V.1 ≤ U.1 →
    HK ⊓ V.1 = HL →
    (V.1.subgroupOf U.1).index = (HL.subgroupOf HK).index →
    ∀ t : AHatSub G A HK, (i t).1 V = t.1 U

/-- The kernel of the projection `G(L|K) → G(L|K)^{ab}` at the level of
representatives: the closed subgroup of `G` generated by `H_L` and the
commutators of `H_K` (for `L|K` Galois, `G(L|K)^{ab} = H_K / DKer`). -/
def DKer (HK HL : Subgroup G) : Subgroup G :=
  (HL ⊔ ⁅HK, HK⁆).topologicalClosure

/-- The augmentation subgroup for the actual conjugation action on completed
norm families. The coordinate relation spells out conjugation of each finite
level, so no arbitrary module action is supplied. -/
noncomputable def completedAugmentation (HK HL : Subgroup G) : Subgroup (AHatSub G A HL) :=
  Subgroup.closure {z | ∃ σ ∈ HK, ∃ a b : AHatSub G A HL,
    (∀ (V W : Lev G HL),
      (∀ g : G, g ∈ W.1 ↔ σ * g * σ⁻¹ ∈ V.1) →
      σ • a.1 W = b.1 V) ∧ z = b * a⁻¹}

/-- The two cyclic class field axioms for the completed norm modules:
the norm index and vanishing of degree-minus-one Tate cohomology. -/
def CompletedClassFieldAxiom (HK : Subgroup G) : Prop :=
  ∀ HU HV : Subgroup G, IsClosed (HU : Set G) → IsClosed (HV : Set G) →
    HU ≤ HK → (HU.subgroupOf HK).index ≠ 0 → ∀ hVU : HV ≤ HU, (HV.subgroupOf HU).index ≠ 0 →
    (∀ σ ∈ HU, ∀ τ ∈ HV, σ * τ * σ⁻¹ ∈ HV) →
    (∃ σ₀ ∈ HU, ∀ τ ∈ HU, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ HV) →
    (hatNorm G A HV HU hVU).range.index = (HV.subgroupOf HU).index ∧
      (hatNorm G A HV HU hVU).ker = completedAugmentation G A HU HV

/-- Frobenius/prime-element normalization at every finite Galois quotient.
For a positive Frobenius lift sigma, the auxiliary subgroup S fixes the
field Sigma in the defining reciprocity formula. Prime elements have
normalized valuation one, expressed without division by the inertia degree.
The predicate constrains a proposed map; it does not assume its existence. -/
def IsCompletedReciprocity (d : G → ZHatModel) (v : A → ZHatModel)
    (HK HL : Subgroup G) (ρ : AHatSub G A HK → G) : Prop :=
  ∀ HM : Subgroup G, IsClosed (HM : Set G) → HL ≤ HM → HM ≤ HK →
    (HM.subgroupOf HK).index ≠ 0 →
    (∀ σ ∈ HK, ∀ τ ∈ HM, σ * τ * σ⁻¹ ∈ HM) →
    ∀ σ ∈ HK,
      (∃ n : ℕ, 0 < n ∧ d σ = ((n * dIndex G d HK : ℕ) : ZHatModel)) →
      ∀ HS : Subgroup G, IsClosed (HS : Set G) → ∀ hSK : HS ≤ HK,
        (HS.subgroupOf HK).index ≠ 0 →
        (HS : Set G) = closure
          (((Subgroup.zpowers σ : Subgroup G) ⊔
            Subgroup.closure {τ : G | τ ∈ HM ∧ d τ = 0} : Subgroup G) : Set G) →
        ∀ π : AHatSub G A HS,
          v (π.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩) =
            (dIndex G d HS : ZHatModel) →
          σ⁻¹ * ρ (hatNorm G A HS HK hSK π) ∈ DKer G HK HM

end LeanNTBench.ClassField.InfiniteNormModule
