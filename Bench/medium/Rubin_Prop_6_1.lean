/- @problem
id:          NT-0384
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Prop.6.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Rubin_Prop_6_1.lean
status:      in-review
targets:     prop_6_1
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/5
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Rubin_Prop_6_1


set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_6_1

/-- The `Δ`-equivariant homomorphisms `Hom(A_L, D_χ)^Δ`, built genuinely as the subgroup of
`A_L →+ D_χ` of maps intertwining the `Δ`-actions `ρA` on `A_L` and `ρD` on `D_χ`. -/
def equivariantHomSubgroup
    {AL Dchi : Type*} [AddCommGroup AL] [AddCommGroup Dchi]
    {Δ : Type*} [Group Δ] (ρA : Δ → AL ≃+ AL) (ρD : Δ → Dchi ≃+ Dchi) :
    AddSubgroup (AL →+ Dchi) where
  carrier := {ψ | ∀ g : Δ, ψ.comp (ρA g).toAddMonoidHom = (ρD g).toAddMonoidHom.comp ψ}
  add_mem' := by
    intro a b ha hb g
    ext x
    have hax := DFunLike.congr_fun (ha g) x
    have hbx := DFunLike.congr_fun (hb g) x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hax hbx ⊢
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hax, hbx, map_add]
  zero_mem' := by intro g; ext x; simp
  neg_mem' := by
    intro a ha g
    ext x
    have hax := DFunLike.congr_fun (ha g) x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hax ⊢
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hax, map_neg]

/-- Interface axiomatizing the standard facts underlying Rubin, *Euler Systems*, Ch. I,
Prop. 6.1, for the natural map `nat : S(K,W) → Hom(A_L, D_χ)^Δ` (restriction to `G_L`
followed by the Artin isomorphism of class field theory).

The fields record exactly the ingredients of the classical restriction–corestriction
argument, none of which is (a conjunct of) the conclusion `Function.Bijective nat`:

* `p`, `p_prime` — the residue characteristic of the coefficient ring `O`;
* `degree`, `degree_coprime` — the degree `[L:K] = |Δ|`, prime to `p` (this encodes the
  hypothesis that `χ` has prime-to-`p` order and `L/K` has prime-to-`p` degree);
* `selmer_p_primary` — `S(K, W)` is a `p`-primary torsion group (it is a subgroup of
  `H¹(K, W)` with `W = D ⊗ O_χ` a `p`-primary coefficient module);
* `hom_p_primary` — `Hom(A_L, D_χ)^Δ` is `p`-primary torsion (`A_L` is a finite group and
  `D_χ` is `p`-primary, so every homomorphism has `p`-power order);
* `cores` — the corestriction map `cor_{L/K}` transported through the Artin isomorphism;
  it lands in `S(K, W)` because corestriction preserves the Selmer local conditions;
* `cores_comp_nat` — `cor_{L/K} ∘ res_{L/K} = [L:K]` on `H¹(K, W)`, hence on `S(K, W)`;
* `nat_comp_cores` — `res_{L/K} ∘ cor_{L/K} = N_Δ = Σ_{g ∈ Δ} g`, which is multiplication
  by `|Δ| = [L:K]` on the `Δ`-invariant subgroup `Hom(A_L, D_χ)^Δ`.

These two composition identities pin the formerly-free map `nat` (and `cores`) by their
defining norm-compatibility properties. In any model of this interface the conclusion is
forced: multiplication by `degree` is bijective on a `p`-primary group when
`gcd(degree, p) = 1`, so `cores_comp_nat` gives injectivity of `nat` and `nat_comp_cores`
gives surjectivity. The intended model (Selmer group, ideal class group, corestriction)
satisfies every field, by inflation–restriction, the norm-composition formulas, and
`p`-primarity of `D_χ`. -/
structure Prop61Interface
    {SKW : Type*} [AddCommGroup SKW]
    {AL Dchi : Type*} [AddCommGroup AL] [AddCommGroup Dchi]
    {Δ : Type*} [Group Δ] (ρA : Δ → AL ≃+ AL) (ρD : Δ → Dchi ≃+ Dchi)
    (nat : SKW →+ equivariantHomSubgroup ρA ρD) where
  /-- The residue characteristic `p` of the coefficient ring `O`. -/
  p : ℕ
  /-- `p` is prime. -/
  p_prime : p.Prime
  /-- The degree `[L:K] = |Δ|` of the abelian extension `L/K`. -/
  degree : ℕ
  /-- `[L:K]` is prime to `p`: `χ` has prime-to-`p` order and `L/K` has prime-to-`p`
  degree. This is the semisimplicity input (the averaging idempotent `|Δ|⁻¹ Σ_g g`
  exists on `p`-primary `Δ`-modules). -/
  degree_coprime : Nat.Coprime degree p
  /-- `S(K, W)` is `p`-primary torsion: every element is killed by a power of `p`. -/
  selmer_p_primary : ∀ s : SKW, ∃ k : ℕ, p ^ k • s = 0
  /-- `Hom(A_L, D_χ)^Δ` is `p`-primary torsion: `A_L` is finite and `D_χ` is `p`-primary,
  so every equivariant homomorphism is killed by a power of `p`. -/
  hom_p_primary : ∀ ψ : equivariantHomSubgroup ρA ρD, ∃ k : ℕ, p ^ k • ψ = 0
  /-- Corestriction `cor_{L/K} : Hom(A_L, D_χ)^Δ = S(L, W)^Δ → S(K, W)` transported
  through the Artin isomorphism; it lands in the Selmer group because corestriction
  preserves the Selmer local conditions. -/
  cores : equivariantHomSubgroup ρA ρD →+ SKW
  /-- `cor_{L/K} ∘ res_{L/K}` is multiplication by `[L:K]` on `H¹(K, W)`, hence on
  `S(K, W)`. -/
  cores_comp_nat : ∀ s : SKW, cores (nat s) = degree • s
  /-- `res_{L/K} ∘ cor_{L/K}` is the norm `N_Δ = Σ_{g ∈ Δ} g`, which acts as
  multiplication by `|Δ| = [L:K]` on the `Δ`-invariants `Hom(A_L, D_χ)^Δ`. -/
  nat_comp_cores : ∀ ψ : equivariantHomSubgroup ρA ρD, nat (cores ψ) = degree • ψ

/-- Conditional formalization of Rubin, *Euler Systems*, Ch. I, Prop. 6.1. The abstract
inputs of the standard proof — the prime-to-`p` degree `[L:K]`, `p`-primarity of the
Selmer group and of `Hom(A_L, D_χ)^Δ`, and the restriction–corestriction maps with their
norm-composition identities — are supplied by `Prop61Interface`; the conclusion is that
the natural map is an isomorphism.

[prop:6.1] *With `χ : G_K → O^×` of finite, prime-to-`p`, order, `T = O_χ`, `L/K` abelian of
degree prime to `p` through which `χ` factors, `Δ = Gal(L/K)`, `D_χ = D ⊗ O_χ`, and `A_L` the
ideal class group of `L`:* `S(K,W) ≅ Hom(A_L, D_χ)^Δ`. -/
theorem prop_6_1
    {SKW : Type*} [AddCommGroup SKW]
    {AL Dchi : Type*} [AddCommGroup AL] [AddCommGroup Dchi]
    {Δ : Type*} [Group Δ] (ρA : Δ → AL ≃+ AL) (ρD : Δ → Dchi ≃+ Dchi)
    (nat : SKW →+ equivariantHomSubgroup ρA ρD)
    (iface : Prop61Interface ρA ρD nat) :
    Function.Bijective nat := by
  sorry

end Rubin_6_1

end Rubin.EulerSystemsBenchmark

end Rubin_Prop_6_1
