/- @problem
id:          NT-0284
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/294
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex4




namespace Sec3

namespace IV_3_ex4

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `Z¹(G,A)`: the group of *continuous* 1-cocycles — all maps `f : G → A` that are
continuous with respect to the discrete topology on `A` (i.e. locally constant) and
satisfy the cocycle condition, in left notation `f(στ) = f(σ) · σ(f(τ))` (the book's
`f(στ) = f(σ)^τ f(τ)` for right modules, p. 284). -/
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

/-- `B¹(G,A)`: the group of 1-coboundaries `f_a(σ) = σ(a)/a` (the book's
`f_a(σ) = a^{σ-1}`, p. 284), `a ∈ A`. -/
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

/-- `H¹(G,A) = Z¹(G,A)/B¹(G,A)` (for a continuous module, `B¹ ⊆ Z¹`; we quotient by
`B¹ ∩ Z¹ = B1.subgroupOf Z1`, which is the same subgroup under the continuity
hypothesis on the module). -/
abbrev H1 : Type _ := Z1 G A ⧸ (B1 G A).subgroupOf (Z1 G A)

variable (N : Subgroup G)

/-- `Z¹(G/g, A^g)` for `g = N`, encoded on representatives: the group of maps
`f : G/N → A` that are continuous (locally constant for the quotient topology),
take values in the fixed module `A^N`, and satisfy the cocycle identity
`f(σ̄τ̄) = f(σ̄) · σ(f(τ̄))` on representatives.  Since the induced `G/N`-action on
`A^N` is `σ̄ • a = σ • a`, this subgroup is canonically `Z¹(G/N, A^N)`; this
encoding avoids transporting the module structure to `G/N` (no choice is involved:
membership pins the honest data). -/
def Z1bar : Subgroup (G ⧸ N → A) where
  carrier := {f | IsLocallyConstant f ∧
    (∀ (q : G ⧸ N) (x : G), x ∈ N → x • f q = f q) ∧
    ∀ σ τ : G, f (QuotientGroup.mk (σ * τ)) =
      f (QuotientGroup.mk σ) * σ • f (QuotientGroup.mk τ)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun q x _ => by simp, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hffix, hf'⟩ ⟨hg, hgfix, hg'⟩
    refine ⟨hf.mul hg, fun q x hx => ?_, fun σ τ => ?_⟩
    · rw [Pi.mul_apply, smul_mul', hffix q x hx, hgfix q x hx]
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf' σ τ, hg' σ τ, smul_mul']
      exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf, hffix, hf'⟩
    refine ⟨hf.inv, fun q x hx => ?_, fun σ τ => ?_⟩
    · rw [Pi.inv_apply, smul_inv', hffix q x hx]
    · rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, hf' σ τ, mul_inv, smul_inv']

/-- `B¹(G/g, A^g)` for `g = N`, on representatives: coboundaries `σ̄ ↦ σ(a)/a` of
elements `a ∈ A^N`. -/
def B1bar : Subgroup (G ⧸ N → A) where
  carrier := {f | ∃ a : A, (∀ x : G, x ∈ N → x • a = a) ∧
    ∀ σ : G, f (QuotientGroup.mk σ) = σ • a / a}
  one_mem' := ⟨1, fun x _ => by simp, fun σ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, hafix, ha⟩ ⟨b, hbfix, hb⟩
    refine ⟨a * b, fun x hx => ?_, fun σ => ?_⟩
    · rw [smul_mul', hafix x hx, hbfix x hx]
    · rw [Pi.mul_apply, ha σ, hb σ, div_mul_div_comm, smul_mul']
  inv_mem' := by
    rintro f ⟨a, hafix, ha⟩
    refine ⟨a⁻¹, fun x hx => ?_, fun σ => ?_⟩
    · rw [smul_inv', hafix x hx]
    · simp only [Pi.inv_apply, ha σ, smul_inv', div_eq_mul_inv, mul_inv, inv_inv,
        mul_comm]

/-- `H¹(G/g, A^g)` for `g = N`, in the representative encoding. -/
abbrev H1bar : Type _ := Z1bar G A N ⧸ (B1bar G A N).subgroupOf (Z1bar G A N)

/-- **Neukirch IV.§3, Exercise 4** (p. 284).
"Let `G` be a profinite group and `A` a continuous `G`-module.  Put
`H¹(G,A) = Z¹(G,A)/B¹(G,A)`, where `Z¹(G,A)` consists of all continuous maps
`f : G → A` (with respect to the discrete topology on `A`) such that
`f(στ) = f(σ)^τ f(τ)`, and `B¹(G,A)` consists of all functions of the form
`f_a(σ) = a^{σ-1}`, `a ∈ A`.  Show that if `g` is a closed normal subgroup of `G`,
then one has an exact sequence
`1 → H¹(G/g, A^g) → H¹(G,A) → H¹(g,A)`."

Encoding: the two arrows are the *inflation* (composition with `G → G/g`) and the
*restriction* (restriction of cocycles to `g`); they are quantified existentially
and pinned by their values on representatives (first two clauses), and exactness of
`1 → · → · → ·` is the injectivity of the inflation together with
`ker(res) = im(inf)` (last two clauses).  The closed subgroup `g = N` carries the
subspace topology, and `G/N` the quotient topology.  Continuity of the module is
the open-stabilizer hypothesis `hA` (condition (iv), p. 276). -/
theorem statement [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hN_normal : N.Normal) (hN_closed : IsClosed (N : Set G)) :
    ∃ (inf : H1bar G A N →* H1 G A) (res : H1 G A →* H1 ↥N A),
      -- `inf` is inflation: on representatives it is composition with `G → G/N`
      (∀ (fb : Z1bar G A N) (F : Z1 G A),
        (∀ σ : G, (F : G → A) σ = (fb : G ⧸ N → A) (QuotientGroup.mk σ)) →
        inf (QuotientGroup.mk fb) = QuotientGroup.mk F) ∧
      -- `res` is restriction: on representatives it is restriction to `N`
      (∀ (F : Z1 G A) (r : Z1 ↥N A),
        (∀ x : ↥N, (r : ↥N → A) x = (F : G → A) ↑x) →
        res (QuotientGroup.mk F) = QuotientGroup.mk r) ∧
      -- exactness at `H¹(G/N, A^N)`:
      Function.Injective inf ∧
      -- exactness at `H¹(G, A)`:
      (∀ x : H1 G A, res x = 1 ↔ ∃ y, inf y = x) := by
  sorry

end IV_3_ex4

end Sec3

end Neukirch_ANT_IV_3_Ex4
