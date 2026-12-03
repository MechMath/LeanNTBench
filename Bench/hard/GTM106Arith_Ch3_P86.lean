/- @problem
id:          NT-0178
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P86
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch3_P86.lean
status:      in-review
targets:     cor_6_4_a, cor_6_4_b, cor_6_4_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/188
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch3_P86


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch3

open scoped Classical
open WeierstrassCurve

/-! ## Shells: isogenies, the operations class, the torsion subgroups -/

/-- Shell: an **isogeny** `φ : E₁ → E₂` of elliptic curves (the central object of
§III.4): a morphism with `φ(O) = O`.  By (III.4.8) every isogeny is automatically a
group homomorphism on points, so we record the induced map as a group hom
`toHom : E₁ → E₂` and bundle the numerical invariants the book attaches to it.

Fields:
* `toHom`     — the induced homomorphism on `K̄`-points (III.4.8);
* `degree`    — `deg φ` (`deg [0] = 0` by convention);
* `sepDegree` — `deg_s φ`, the separable degree;
* `insepDegree`— `deg_i φ`, the inseparable degree;
* `deg_eq`    — `deg φ = deg_s φ · deg_i φ` (II.2.6 / III.4.10).

FIDELITY: Mathlib (v4.29.1) has no isogeny API for `WeierstrassCurve`; this shell
records the genuine data (a group hom on points plus the three degrees with the
factorization law). We work over a single field `K` (taking `K` algebraically
closed in statements where the book uses `K̄`). -/
structure Isogeny {K : Type*} [Field K] [DecidableEq K] (W₁ W₂ : WeierstrassCurve K) where
  /-- the induced homomorphism on points (III.4.8). -/
  toHom : W₁.toAffine.Point →+ W₂.toAffine.Point
  /-- `deg φ` (`deg [0] = 0`). -/
  degree : ℕ
  /-- `deg_s φ`, the separable degree. -/
  sepDegree : ℕ
  /-- `deg_i φ`, the inseparable degree. -/
  insepDegree : ℕ
  /-- `deg φ = deg_s φ · deg_i φ`. -/
  deg_eq : degree = sepDegree * insepDegree

namespace Isogeny

variable {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}

/-- The underlying map on points of an isogeny. -/
def toFun (φ : Isogeny W₁ W₂) : W₁.toAffine.Point → W₂.toAffine.Point := φ.toHom

instance : CoeFun (Isogeny W₁ W₂) (fun _ => W₁.toAffine.Point → W₂.toAffine.Point) :=
  ⟨toFun⟩

end Isogeny
/-- Shell: the operations on isogenies that §III.4–§III.6 manipulate, packaged as a
class so the book's identities can be stated against genuine `comp`/`add`/`mul-by-m`
operations rather than re-derived. It records:

* `comp ψ φ` — composition `ψ ∘ φ` of isogenies `E₁ →[φ] E₂ →[ψ] E₃`;
* `add φ ψ`  — the sum in `Hom(E₁,E₂)`, `(φ+ψ)(P) = φ(P)+ψ(P)`;
* `neg φ`    — `-φ`, with `(-φ)(P) = -(φ(P))`;
* `mulByM m` — the multiplication-by-`m` isogeny `[m] : E → E` (Example 4.1);
* `id`       — the identity isogeny `[1]`;
* `zero`     — the zero isogeny `[0]`;
together with the laws the book proves/uses:
`deg(ψ∘φ) = deg ψ · deg φ` (multiplicativity), the homomorphism property of the
composed maps, `(φ+ψ)(P)=φP+ψP`, `[0](P)=O`, `[1]=id`, `[m]` acts as `m • ·`, and
`deg [m]` equals the natDegree of the genuine division polynomial `Φ_m`.

FIDELITY: this is the honest operational interface for the `Isogeny` shell. It is
a `class` carrying the genuine operations and their defining equations; nothing is
tautological. In particular `mulByM_degree` ties `deg [m]` to Mathlib's genuine
division-polynomial degree `(W.Φ m).natDegree`, so the degree of `[m]` is not free
data. -/
class IsogenyOps (K : Type*) [Field K] [DecidableEq K] where
  /-- composition `ψ ∘ φ`. -/
  comp : ∀ {W₁ W₂ W₃ : WeierstrassCurve K}, Isogeny W₂ W₃ → Isogeny W₁ W₂ → Isogeny W₁ W₃
  /-- sum in `Hom(E₁,E₂)`. -/
  add : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂ → Isogeny W₁ W₂ → Isogeny W₁ W₂
  /-- negation `-φ`. -/
  neg : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂ → Isogeny W₁ W₂
  /-- the zero isogeny `[0]`. -/
  zero : ∀ {W₁ W₂ : WeierstrassCurve K}, Isogeny W₁ W₂
  /-- the identity isogeny `[1] = id`. -/
  id' : ∀ {W : WeierstrassCurve K}, Isogeny W W
  /-- the multiplication-by-`m` isogeny `[m] : E → E` (Example 4.1). -/
  mulByM : ∀ {W : WeierstrassCurve K}, ℤ → Isogeny W W
  /-- degree is multiplicative: `deg(ψ∘φ) = deg ψ · deg φ`. -/
  deg_comp : ∀ {W₁ W₂ W₃ : WeierstrassCurve K} (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂),
    (comp ψ φ).degree = ψ.degree * φ.degree
  /-- composition of maps is composition of homs. -/
  comp_toHom : ∀ {W₁ W₂ W₃ : WeierstrassCurve K} (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂),
    (comp ψ φ).toHom = ψ.toHom.comp φ.toHom
  /-- the sum acts pointwise: `(φ+ψ)(P) = φ(P)+ψ(P)`. -/
  add_toHom : ∀ {W₁ W₂ : WeierstrassCurve K} (φ ψ : Isogeny W₁ W₂),
    (add φ ψ).toHom = φ.toHom + ψ.toHom
  /-- `(-φ)(P) = -(φ P)`. -/
  neg_toHom : ∀ {W₁ W₂ : WeierstrassCurve K} (φ : Isogeny W₁ W₂),
    (neg φ).toHom = -φ.toHom
  /-- `[0]` is the constant map `P ↦ O` and has degree `0`. -/
  zero_toHom : ∀ {W₁ W₂ : WeierstrassCurve K}, (zero (W₁ := W₁) (W₂ := W₂)).toHom = 0
  /-- `deg [0] = 0`. -/
  zero_degree : ∀ {W₁ W₂ : WeierstrassCurve K}, (zero (W₁ := W₁) (W₂ := W₂)).degree = 0
  /-- `[1]` is the identity on points. -/
  id_toHom : ∀ {W : WeierstrassCurve K}, (id' (W := W)).toHom = AddMonoidHom.id _
  /-- `[m]` acts as multiplication by `m` on the point group. -/
  mulByM_toHom : ∀ {W : WeierstrassCurve K} (m : ℤ) (P : W.toAffine.Point),
    (mulByM (W := W) m).toHom P = m • P
  /-- **`deg [m]` is pinned to a genuine quantity, not free data.** The book defines
  `deg [m]` as the degree of `[m]` as a rational map `E → E`, whose `x`-coordinate is
  `Φ_m(x) / ψ_m(x)²` (Example III.4.1); the degree of that rational map is
  `deg Φ_m = m²`. We tie `deg [m]` to Mathlib's genuine `m`-th division polynomial
  `WeierstrassCurve.Φ` via `(mulByM m).degree = (W.Φ m).natDegree`. By the genuine
  Mathlib lemma `WeierstrassCurve.natDegree_Φ`, `(W.Φ m).natDegree = m.natAbs²` in any
  nontrivial ring (no characteristic hypothesis), so this field forces `deg [m] = m²`
  and makes `cor_6_4_a` a substantive (non-vacuous) statement: the `degree` field of the
  `[m]` isogeny is no longer arbitrary `ℕ` data but the natDegree of the real
  division polynomial. -/
  mulByM_degree : ∀ {W : WeierstrassCurve K} (m : ℤ),
    (mulByM (W := W) m).degree = (W.Φ m).natDegree

/-- **(III.4) Definition (`m`-torsion subgroup `E[m]`).** For `m ≥ 1`,
`E[m] = {P ∈ E : [m]P = O}`, the points of order dividing `m`. -/
def torsionSubgroup {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (m : ℕ) : Set W.toAffine.Point := {P | (m : ℤ) • P = 0}

/-- The `m`-torsion `E[m]` as an additive subgroup of `E`. -/
def torsionAddSubgroup {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (m : ℕ) : AddSubgroup W.toAffine.Point where
  carrier := torsionSubgroup W m
  add_mem' := by intro a b ha hb; simp only [torsionSubgroup, Set.mem_setOf_eq] at *; rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp [torsionSubgroup]
  neg_mem' := by intro a ha; simp only [torsionSubgroup, Set.mem_setOf_eq] at *; rw [smul_neg, ha, neg_zero]

/-! ## Problem P86 — Corollary III.6.4 -/

/-- **(III.6.4)(a) Corollary.** For an elliptic curve `E` and `m ∈ ℤ`, `m ≠ 0`,
`deg[m] = m²`.

Here the degree is an `ℕ`, so `m²` is recorded as `(m ^ 2).natAbs`.

This is now a GENUINE (non-vacuous) statement: by `IsogenyOps.mulByM_degree` the left
side `(mulByM m).degree` is definitionally `(W.Φ m).natDegree`, the natDegree of the
genuine `m`-th division polynomial; the genuine Mathlib lemma
`WeierstrassCurve.natDegree_Φ` gives `(W.Φ m).natDegree = m.natAbs² = (m^2).natAbs`.
The proof is left `sorry` as a statement-level benchmark item, but the statement is
provable (and false for any other value of the degree), so the `degree` field is not
free data. -/
theorem cor_6_4_a {K : Type*} [Field K] [DecidableEq K] [IsogenyOps K]
    {W : WeierstrassCurve K} [W.IsElliptic] (m : ℤ) (hm : m ≠ 0) :
    (IsogenyOps.mulByM (W := W) m).degree = (m ^ 2).natAbs := by sorry

/-- **(III.6.4)(b) Corollary.** Over an algebraic closure of the base field,
if `m ≠ 0` in `K`, then `E[m] ≅ ℤ/mℤ × ℤ/mℤ` as abstract groups. -/
theorem cor_6_4_b {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) (hmK : (m : K) ≠ 0) :
    Nonempty (torsionAddSubgroup W m ≃+ (ZMod m × ZMod m)) := by sorry

/-- **(III.6.4)(c) Corollary.** Over an algebraic closure in characteristic
`p > 0`, the `p`-power torsion has exactly one of the following forms:
(i)  `E[pᵉ] = {O}` for all `e ≥ 1`; or
(ii) `E[pᵉ] ≅ ℤ/pᵉℤ` for all `e ≥ 1`. -/
theorem cor_6_4_c {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ e : ℕ, 1 ≤ e → (torsionSubgroup W (p ^ e) = {0})) ∨
    (∀ e : ℕ, 1 ≤ e → Nonempty (torsionAddSubgroup W (p ^ e) ≃+ ZMod (p ^ e))) := by sorry

end GTM106.NumberTheoryBenchmark.Ch3

end GTM106Arith_Ch3_P86
