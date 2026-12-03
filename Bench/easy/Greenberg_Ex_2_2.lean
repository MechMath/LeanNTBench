/- @problem
id:          NT-0210
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_2.lean
status:      in-review
targets:     ex_2_2, ex_2_2_1, ex_2_2_2, ex_2_2_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/220
upstream:
reviewed_by:
defects:
-/
import Common.Iwasawa.ContinuousH1

namespace Greenberg_Ex_2_2


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

open LeanNTBench.Iwasawa

section Greenberg_2_2

/-! First cohomology is always a cocycle quotient. The finite cyclic model
is defined below; the Z_p case uses actual continuous cocycles from Common. -/

/-- 1-cocycles of the cyclic group `ZMod m` acting on `A` through `i ↦ σ ^ i.val`:
functions `f : ZMod m → A` with `f (i + j) = f i + σ^i.val (f j)`. -/
def cyclicOneCocycles (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) :
    AddSubgroup (ZMod m → A) where
  carrier := {f | ∀ i j : ZMod m, f (i + j) = f i + (σ ^ i.val) (f j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro f g hf hg i j
    simp only [Pi.add_apply, hf i j, hg i j, map_add]
    abel
  neg_mem' := by
    intro f hf i j
    simp only [Pi.neg_apply, hf i j, map_neg]
    abel

/-- The 1-coboundary map for the cyclic group `ZMod m` acting through
`i ↦ σ ^ i.val`: it sends `b : A` to the coboundary `i ↦ σ^i.val b - b`. -/
def cyclicOneCoboundary (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) :
    A →+ (ZMod m → A) :=
  AddMonoidHom.mk' (fun b => fun i => (σ ^ i.val) b - b) (by
    intro a b
    funext i
    simp only [map_add, Pi.add_apply]
    abel)

/-- `H¹(G, A)` for the cyclic group `G = ZMod m` acting through `i ↦ σ ^ i.val`:
1-cocycles modulo 1-coboundaries.  (Modding by the *intersection* of the
coboundaries with the cocycles is book-keeping: when `σ ^ m = 1` every
coboundary is a cocycle.) -/
abbrev cyclicH1 (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) : Type :=
  cyclicOneCocycles m σ ⧸
    ((cyclicOneCoboundary m σ).range.addSubgroupOf (cyclicOneCocycles m σ))

/-- **Exercise 2.2.** Let `G = ⟨σ⟩` be a finite cyclic group of order `m` acting
on an abelian group `A` (additive).  Then `H¹(G,A) = ker(N)/im(σ-1)`, where
`N(a) = ∑_{i=0}^{m-1} σⁱ(a)` is the norm and `(σ-1)(a) = σ(a)-a`.

`G` is modelled as `ZMod m` acting through `i ↦ σ ^ i.val` (a genuine action
because `σ ^ m = 1`), and `H¹(G,A) := cyclicH1 m σ` is *defined* as 1-cocycles
modulo 1-coboundaries.  The displayed isomorphism is therefore genuine
content: a 1-cocycle `f` is determined by its value `f 1` on the generator,
that value ranges exactly over `ker N`, and under this correspondence the
coboundaries become `im(σ-1)`. -/
theorem ex_2_2 {A : Type} [AddCommGroup A] (m : ℕ) (hm : 0 < m) (σ : A ≃+ A)
    (hσ : σ ^ m = 1)
    (norm : A →+ A) (sub : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom)
    (hsub : sub = (σ : A ≃+ A).toAddMonoidHom - AddMonoidHom.id A) :
    -- `H¹(G,A) ≅ ker(N)/im(σ-1)`:
    Nonempty (cyclicH1 m σ ≃+ (norm.ker ⧸ (sub.range.addSubgroupOf norm.ker))) := by
  sorry

/-- **Exercise 2.2 (1).** A continuous Z_p-action on a finite p-group has
first continuous cohomology equal to its generator coinvariants. The action
is an actual homomorphism from Z_p with continuous orbit maps. -/
theorem ex_2_2_1 {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Finite A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    Nonempty (ρ.H1 ≃+
      (A ⧸ (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).range)) := by
  sorry

/-- **Exercise 2.2 (2).** For a continuous Z_p-action on a discrete p-primary
group, every element is fixed by some p-power of the generator, and first
continuous cohomology is the generator coinvariant group. The fixed-point
union is a conclusion, not an assumption encoding continuity. -/
theorem ex_2_2_2 {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    (∀ a : A, ∃ n : ℕ, (ρ.generator ^ (p ^ n)) a = a) ∧
    Nonempty (ρ.H1 ≃+
      (A ⧸ (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).range)) := by
  sorry

/-- **Exercise 2.2 (3).** For A isomorphic to (Q_p/Z_p)^r with a continuous
Z_p-action, H0 and H1 have the same Z_p-corank; if H0 is finite then H1 is
trivial. H0 is the generator-fixed subgroup and H1 is the actual
continuous cocycle quotient. Corank is the rank of the actual discrete
dual module, not an interface supplied with additivity or vanishing facts. -/
theorem ex_2_2_3 {p : ℕ} [Fact p.Prime] (r : ℕ) {A : Type}
    [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p)))
    (ρ : ZpAction p A) :
    zpCorank p (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).ker =
      zpCorank p (ρ.H1) ∧
    (Finite (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).ker →
      Subsingleton (ρ.H1)) := by
  sorry

end Greenberg_2_2

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_2_2
