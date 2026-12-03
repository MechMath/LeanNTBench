/- @problem
id:          NT-0308
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex6.lean
status:      in-review
targets:     statement_i, statement_ii, statement_iii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/318
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex6



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex6

instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ` as `∏_p ℤ_p` (see `IV_6_ex1.ZHatModel`). -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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

/-- The class field axiom (see `IV_6_ex1.ClassFieldAxiom`).  Its two clauses,
for cyclic finite `L|K`, are exactly `#H⁰(G(L|K), A_L) = [L:K]` (as an index)
and `#H⁻¹(G(L|K), A_L) = 1` (norm-one elements = augmentation subgroup). -/
noncomputable def ClassFieldAxiom : Prop :=
  ∀ U V : Subgroup G, IsOpen (U : Set G) → IsOpen (V : Set G) → V ≤ U →
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) →
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index = (V.subgroupOf U).index ∧
    (∀ a ∈ fixedSub G A V, (transNorm G A U V a = 1 ↔ a ∈ augGroup G A U V))

/-- The transfer into the topological abelianization (see `IV_6_ex5.VerHom`). -/
noncomputable def VerHom (U V : Subgroup G) (h : V ≤ U) [(V.subgroupOf U).FiniteIndex] :
    ↥U →* TopologicalAbelianization ↥V :=
  MonoidHom.transfer ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
    (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- Conjugation-invariance of a class in `G_L^{ab}` (see `IV_6_ex5.ConjFixed`). -/
def ConjFixed (V : Subgroup G) (σ : G) (y : TopologicalAbelianization ↥V) : Prop :=
  ∀ τ : ↥V, (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = y →
    ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) = y

/-- The scd-2 hypothesis of the exercise: for every finite Galois `L|K`
(closed `V ≤ U` of finite index, `V` normal in `U`, `K` an arbitrary field),
`Ver : G_K^{ab} → (G_L^{ab})^{G(L|K)}` is
an isomorphism — encoded on representatives: the kernel of
`VerHom : G_K → G_L^{ab}` is exactly `cl[G_K, G_K]` (injectivity on
`G_K^{ab}`), every value is `G(L|K)`-invariant, and every invariant class is
a value (surjectivity onto the invariants). -/
noncomputable def VerIso : Prop :=
  ∀ (U V : Subgroup G) (_ : IsClosed (U : Set G)) (_ : IsClosed (V : Set G))
    (hVU : V ≤ U) (_ : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    [(V.subgroupOf U).FiniteIndex],
    (∀ x : ↥U, VerHom G U V hVU x = 1 ↔ x ∈ (commutator ↥U).topologicalClosure) ∧
    (∀ x : ↥U, ∀ σ ∈ U, ConjFixed G V σ (VerHom G U V hVU x)) ∧
    (∀ y : TopologicalAbelianization ↥V,
      (∀ σ ∈ U, ConjFixed G V σ y) → ∃ x : ↥U, VerHom G U V hVU x = y)

/-- The identification `A_K = G_K^{ab}` of the tautological theory: a family
of isomorphisms `ι U : G_U^{ab} ≃ A^U` (for `U` open), compatible with the
transfer (for `V ≤ U`, `ι V ∘ Ver_{U,V} = (inclusion A^U ⊆ A^V) ∘ ι U` — this
is how `A = varinjlim G_K^{ab}` is glued) and with conjugation (the `G`-action
on `A` corresponds to conjugation `G_U^{ab} → G_{σUσ⁻¹}^{ab}`).  This is the
hypotheses-gated encoding of "`put A_K = G_K^{ab}` and form the direct limit
`A = varinjlim A_K` via the transfer; then `A_K` is identified with `A^{G_K}`". -/
noncomputable def TautologicalModule
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U))) : Prop :=
  (∀ (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex],
    ∀ x : ↥U,
      ((ι V hV (VerHom G U V hVU x) : ↥(fixedSub G A V)) : A) =
        ((ι U hU (QuotientGroup.mk x) : ↥(fixedSub G A U)) : A)) ∧
  (∀ (U W : Subgroup G) (hU : IsOpen (U : Set G)) (hW : IsOpen (W : Set G)) (σ : G),
    (∀ g : G, g ∈ W ↔ σ⁻¹ * g * σ ∈ U) →
    ∀ (τ : ↥U) (h : σ * ↑τ * σ⁻¹ ∈ W),
      σ • ((ι U hU (QuotientGroup.mk τ) : ↥(fixedSub G A U)) : A) =
        ((ι W hW (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥W)) : ↥(fixedSub G A W)) : A))

/-- **Neukirch IV.§6, Exercise 6, part 1** (book p. 306).

"(Tautological class field theory.)  Assume that the profinite group `G`
satisfies: for every finite Galois extension `L|K`,
`Ver : G_K^{ab} → (G_L^{ab})^{G(L|K)}` is an isomorphism.  (These are the
profinite groups of 'strict cohomological dimension 2'; see [145], chap. III,
th. (3.6.4).)  Put `A_K = G_K^{ab}` and form the direct limit
`A = varinjlim A_K` via the transfer.  Then `A_K` is identified with `A^{G_K}`.
Show that for every cyclic extension `L|K` one has
`#H^i(G(L|K), A_L) = [L:K]` for `i = 0` and `= 1` for `i = -1`" — i.e. the
class field axiom holds for the `G`-module `A`.

Encoding/deviation: instead of constructing the direct limit, the module `A`
together with the identifications `ι` is quantified with the gluing
hypotheses (`TautologicalModule`); this pins `A` up to canonical isomorphism. -/
theorem statement_i
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι) :
    ClassFieldAxiom G A := by
  sorry

/-- **Neukirch IV.§6, Exercise 6, part 2** (book p. 306).

"… and that for every surjective homomorphism `d : G → Ẑ`, the induced map
`v : A_k = G^{ab} → Ẑ` is a henselian valuation with respect to `d`."

The induced `v` is pinned on `A_k = ι(⊤)(G^{ab})` by `v(ι(σ mod cl[G,G])) = d σ`
(well-defined because `d` kills `cl[G,G]`, as `Ẑ` is abelian and `d` is a
continuous homomorphism). -/
theorem statement_ii
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (d : G → ZHatModel) (hd_hom : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    ∃ v : A → ZHatModel,
      (∀ σ : G,
        v ((ι ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)
            (QuotientGroup.mk (⟨σ, Subgroup.mem_top σ⟩ : ↥(⊤ : Subgroup G))) :
              ↥(fixedSub G A (⊤ : Subgroup G))) : A) = d σ) ∧
      (∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
        b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b) ∧
      IsHenselian G A d v := by
  sorry

/-- **Neukirch IV.§6, Exercise 6, part 3** (book p. 306).

"The corresponding reciprocity map `r_{L|K} : G(L|K) → A_K/N_{L|K}A_L` is
essentially the identity."

Encoding: for every finite cyclic `L|K` (the book prints `r_{L|K}` without
`^{ab}` — cyclic in context; transcription note 4), the map *induced by the
identity* `σ ↦ σ` — i.e. by `A_K = G_K^{ab} ∋ ι(σ) ↦ σ mod G_L` — is a
well-defined isomorphism `A_K/N_{L|K}A_L ≃ G(L|K)`.  This is precisely
"the reciprocity map is essentially the identity" (our `e` is the inverse
direction of the book's `r_{L|K}`). -/
theorem statement_iii
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hVer : VerIso G)
    (ι : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      (TopologicalAbelianization ↥U ≃* ↥(fixedSub G A U)))
    (hι : TautologicalModule G A ι)
    (U V : Subgroup G) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hVU : V ≤ U)
    (hGal : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    (hcyc : ∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V)
    [instN : (V.subgroupOf U).Normal] :
    ∃ e : (↥(fixedSub G A U) ⧸ (normGroup G A U V).subgroupOf (fixedSub G A U)) ≃*
        (↥U ⧸ V.subgroupOf U),
      ∀ σ : ↥U,
        e (QuotientGroup.mk (ι U hU (QuotientGroup.mk σ))) = QuotientGroup.mk σ := by
  sorry

end IV_6_ex6

end Sec6A

end Neukirch_ANT_IV_6_Ex6
