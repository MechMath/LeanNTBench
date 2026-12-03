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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end BrinonConrad_5_2_1

end Admissible

end PAdicHodge.Section05

end BrinonConrad_Thm_5_2_1
