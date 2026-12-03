/- @problem
id:          NT-0387
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Thm.2.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Rubin_Thm_2_3.lean
status:      staging
targets:     thm_2_3
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/8
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_2_3

/-- **Euler system** (`= def_1_1` upstream). Fix a number field `K`, a `p`-adic representation
`T` of `G_K`, an infinite abelian extension `𝒦/K`, and an ideal `𝒩`. An Euler system for
`(T, 𝒦, 𝒩)` is a family `c = {c_F ∈ H^1(F,T) : K ⊂_f F ⊂ 𝒦}` of cohomology classes satisfying
the distribution relation
`Cor_{F'/F}(c_{F'}) = (∏_{q ∈ Σ(F'/F)} P(Fr_q⁻¹ | T*; Fr_q⁻¹)) · c_F` for `F ⊆ F'`.

Here `Fields` indexes the finite subextensions; `H1 F = H^1(F,T)`; `cor` is corestriction;
`eulerFactor` is the Euler-factor scalar; `c` is the family of classes. -/
structure EulerSystemData
    (O : Type*) [CommRing O]
    (Fields : Type*) [Preorder Fields]
    (H1 : Fields → Type*) [∀ F, AddCommGroup (H1 F)] [∀ F, Module O (H1 F)]
    (cor : ∀ {F F' : Fields}, F ≤ F' → H1 F' →ₗ[O] H1 F)
    (eulerFactor : ∀ {F F' : Fields}, F ≤ F' → O)
    (c : ∀ F, H1 F) where
  /-- the Euler-system distribution relation
  `Cor_{F'/F}(c_{F'}) = (∏_{q∈Σ(F'/F)} P(Fr_q⁻¹|T*;Fr_q⁻¹)) c_F`. -/
  distribution : ∀ {F F' : Fields} (h : F ≤ F'),
    cor h (c F') = (eulerFactor h) • c F

/-- **Hypotheses `Hyp(K,V)`** (`= hyp_K_V` upstream). (i) There is `τ ∈ G_K` acting trivially
on `μ_{p^∞}`, on `(O_K^×)^{1/p^∞}` and on `K(1)`. (ii) `V = T ⊗ Φ` is an irreducible
`Φ[G_K]`-module.

Rendering: `rho` is the `G`-representation on the `Φ`-vector space `V`; condition (ii) is the
genuine irreducibility statement that `V ≠ 0` and every `G`-stable `Φ`-subspace of `V` is `⊥`
or `⊤`; the three triviality requirements of (i) on `τ` are abstracted into the predicate
`triv` (the cyclotomic/unit/`K(1)` towers are not available in Mathlib), and (i) asserts the
existence of such a `τ`. -/
structure HypKV
    (Phi : Type*) [Field Phi]
    (G : Type*) [Group G]
    (V : Type*) [AddCommGroup V] [Module Phi V]
    (rho : Representation Phi G V)
    (triv : G → Prop) : Prop where
  exists_tau : ∃ τ : G, triv τ
  nontrivial_V : Nontrivial V
  irreducible_V : ∀ U : Submodule Phi V,
    (∀ (g : G) (v : V), v ∈ U → rho g v ∈ U) → U = ⊥ ∨ U = ⊤

/-- **Interface for the proof of Rubin, *Euler Systems*, Thm. 2.3** (Ch. II statement, proved
by the Ch. IV Kolyvagin-derivative machine). It binds the abstract data of the statement to
each other and axiomatizes the standard inputs of the argument:

* `p`, `p_prime` — the residue characteristic of the coefficient ring `O`;
* `base`, `base_bot`, `baseEquiv`, `baseEquiv_c` — the bottom field `K` of the tower and the
  identification `H^1(K,T) ≃ H1K` carrying the Euler-system bottom class `c_K` to `cK`, so the
  statement is no longer invariant under replacing `cK` by data unrelated to `es`;
* `tors_carrier` — `tors` is exactly the `p`-power-torsion submodule of `H^1(K,T)`;
* `kappa_base`, `kappa_derived` — the Kolyvagin derivative classes `κ_{F,p^n} ∈ H^1(K,T/p^n)`
  are built additively from the Euler-system classes `c_F` at the auxiliary levels `F`
  (derivative operator `D_F` followed by the `Hyp`-controlled descent), with bottom class
  `κ_{K,p^n} = c_K mod p^n`; the norm-compatibility input at auxiliary levels, with its
  Euler-factor twist, is the field `es.distribution`;
* `red_control` — Krull-intersection control: `H^1(K,T)` is a finitely generated `O`-module,
  so a non-torsion class stays non-`p^m`-divisible after reduction mod `p^n` for some fixed
  `m` and all `n ≥ m`;
* `selmer_p_primary`, `selmer_layer_finite` — `S_{Σ_p}(K,W^*)` is a discrete `p`-primary
  module whose `p^k`-torsion layers are finite (finiteness of `H^1(K,W^*[p^k])` for the finite
  Galois module `W^*[p^k]`, Rubin App. B);
* `bound_from_kolyvagin` — the core Ch. IV bound: given genuine irreducibility of `V`, `T` not
  the one-dimensional trivial representation, and an element `τ` as in `Hyp(K,V)(i)` (the
  inputs consumed by the Chebotarev choice of Kolyvagin primes), local Tate duality and
  Poitou–Tate global duality convert non-`p^m`-divisibility of the bottom derivative class
  `κ_{K,p^n}` into annihilation of the level-`p^n` Selmer layer by `p^(m + errBound)`, where
  the constant `errBound` absorbs the bounded length/index error terms of the bookkeeping
  (`𝔪`-versus-`p` divisibility, `H^0`/`H^2` torsion constants).

No field states finiteness of `SKWstar` (nor any direct Selmer bound): the conclusion of
`thm_2_3` follows only by combining `red_control` (fired by `c_K ∉ tors`), `kappa_base`,
`bound_from_kolyvagin` (fired by `Hyp(K,V)` and the nontriviality of `T`),
`selmer_p_primary`, and `selmer_layer_finite`. -/
structure Thm23Setup
    {O : Type*} [CommRing O]
    {Fields : Type*} [Preorder Fields]
    {H1 : Fields → Type*} [∀ F, AddCommGroup (H1 F)] [∀ F, Module O (H1 F)]
    {cor : ∀ {F F' : Fields}, F ≤ F' → H1 F' →ₗ[O] H1 F}
    {eulerFactor : ∀ {F F' : Fields}, F ≤ F' → O}
    {c : ∀ F, H1 F}
    (es : EulerSystemData O Fields H1 cor eulerFactor c)
    {Phi : Type*} [Field Phi] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module Phi V]
    (rho : Representation Phi G V) (triv : G → Prop)
    {H1K : Type*} [AddCommGroup H1K] [Module O H1K]
    (cK : H1K) (tors : Submodule O H1K)
    {DerivedH : ℕ → Type*} [∀ n, AddCommGroup (DerivedH n)] [∀ n, Module O (DerivedH n)]
    (red : ∀ n : ℕ, H1K →ₗ[O] DerivedH n)
    (kappa : ∀ n : ℕ, Fields → DerivedH n)
    (SKWstar : Type*) [AddCommGroup SKWstar] where
  /-- the residue characteristic of `O`. -/
  p : ℕ
  p_prime : p.Prime
  /-- bookkeeping constant absorbing the bounded error terms of the Ch. IV index computation. -/
  errBound : ℕ
  /-- the bottom field `K` of the tower `K ⊂_f F ⊂ 𝒦`. -/
  base : Fields
  base_bot : ∀ F : Fields, base ≤ F
  /-- identification of the abstract `H^1(K,T)` with the bottom cohomology of the tower. -/
  baseEquiv : H1 base ≃ₗ[O] H1K
  /-- `cK` is the Euler system's bottom class `c_K`. -/
  baseEquiv_c : baseEquiv (c base) = cK
  /-- `tors` is the `p`-power-torsion submodule `H^1(K,T)_tors`. -/
  tors_carrier : ∀ x : H1K, x ∈ tors ↔ ∃ k : ℕ, (p ^ k : ℕ) • x = 0
  /-- the bottom Kolyvagin derivative class is `κ_{K,p^n} = c_K mod p^n`. -/
  kappa_base : ∀ n : ℕ, kappa n base = red n cK
  /-- each derivative class `κ_{F,p^n}` is built additively from the Euler-system class `c_F`
  (Kolyvagin derivative operator followed by descent). -/
  kappa_derived : ∀ (n : ℕ) (F : Fields), ∃ d : H1 F →+ DerivedH n, d (c F) = kappa n F
  /-- Krull-intersection control in the finitely generated `O`-module `H^1(K,T)`: a
  non-torsion class is not infinitely `p`-divisible after reduction mod `p^n`. -/
  red_control : cK ∉ tors →
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ y : DerivedH n, red n cK ≠ (p ^ m : ℕ) • y
  /-- `S_{Σ_p}(K,W^*)` is a discrete `p`-primary module. -/
  selmer_p_primary : ∀ x : SKWstar, ∃ k : ℕ, (p ^ k : ℕ) • x = 0
  /-- each `p^k`-torsion layer of `S_{Σ_p}(K,W^*)` is finite (cofinite generation; standard
  finiteness of `H^1(K, W^*[p^k])`). -/
  selmer_layer_finite : ∀ k : ℕ, Finite {x : SKWstar // (p ^ k : ℕ) • x = 0}
  /-- the Kolyvagin/Chebotarev/duality bound of Ch. IV: given the irreducibility of `V`, the
  nontriviality of `T`, and a `τ` as in `Hyp(K,V)(i)`, non-`p^m`-divisibility of the bottom
  derivative class `κ_{K,p^n}` forces `p^(m + errBound)` to annihilate the `p^n`-torsion
  layer of the Selmer group. -/
  bound_from_kolyvagin :
    (∀ U : Submodule Phi V, (∀ (g : G) (v : V), v ∈ U → rho g v ∈ U) → U = ⊥ ∨ U = ⊤) →
    (¬ (Module.finrank Phi V = 1 ∧ ∀ g : G, rho g = LinearMap.id)) →
    ∀ τ : G, triv τ →
    ∀ n m : ℕ, m ≤ n →
    (∀ y : DerivedH n, kappa n base ≠ (p ^ m : ℕ) • y) →
    ∀ x : SKWstar, (p ^ n : ℕ) • x = 0 → (p ^ (m + errBound) : ℕ) • x = 0

/-- [thm:2.3] *Suppose `V` satisfies `Hyp(K,V)` and `T` is not the one-dimensional trivial
representation. If `c` is an Euler system for `T` and `c_K ∉ H^1(K,T)_tors`, then
`S_{Σ_p}(K,W*)` is finite.* (Holds even if `p = 2`.)

Conditional formalization. Number-field Galois cohomology, Selmer groups, and the Kolyvagin
derivative construction are not available in Mathlib, so the standard inputs of Rubin's
Ch. II/IV argument are axiomatized by the interface `Thm23Setup` (see its docstring): the
Kolyvagin derivative classes `kappa` obtained from the Euler system `es` (whose
norm-compatibility/distribution relation with the Euler-factor twist is `es.distribution`),
the Chebotarev/local-global-duality annihilation bound `bound_from_kolyvagin` (conditional on
the genuine irreducibility from `Hyp(K,V)`, on the auxiliary element `τ`, and on `T` not
being the one-dimensional trivial representation `hnt`), the Krull-intersection divisibility
control `red_control` for the finitely generated `O`-module `H^1(K,T)`, and the standard
discreteness and cofinite-generation properties of `S_{Σ_p}(K,W^*)`. The hypothesis
`c_K ∉ H^1(K,T)_tors` is `hcK`, with `tors` pinned to the `p`-power-torsion submodule by
`tors_carrier` and `cK` pinned to the Euler system's bottom class by `baseEquiv_c`. No single
field of the interface states the conclusion: `Finite SKWstar` follows only by combining
`hcK`, `red_control`, `kappa_base`, `bound_from_kolyvagin` (fed with `hKV.irreducible_V`,
`hKV.exists_tau`, and `hnt`), `selmer_p_primary`, and `selmer_layer_finite`. -/
theorem thm_2_3
    {O : Type*} [CommRing O]
    {Fields : Type*} [Preorder Fields]
    {H1 : Fields → Type*} [∀ F, AddCommGroup (H1 F)] [∀ F, Module O (H1 F)]
    {cor : ∀ {F F' : Fields}, F ≤ F' → H1 F' →ₗ[O] H1 F}
    {eulerFactor : ∀ {F F' : Fields}, F ≤ F' → O}
    {c : ∀ F, H1 F}
    (es : EulerSystemData O Fields H1 cor eulerFactor c)
    {Phi : Type*} [Field Phi] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module Phi V]
    {rho : Representation Phi G V} {triv : G → Prop}
    (hKV : HypKV Phi G V rho triv)
    (hnt : ¬ (Module.finrank Phi V = 1 ∧ ∀ g : G, rho g = LinearMap.id))
    {H1K : Type*} [AddCommGroup H1K] [Module O H1K]
    (cK : H1K) (tors : Submodule O H1K) (hcK : cK ∉ tors)
    {DerivedH : ℕ → Type*} [∀ n, AddCommGroup (DerivedH n)] [∀ n, Module O (DerivedH n)]
    (red : ∀ n : ℕ, H1K →ₗ[O] DerivedH n)
    (kappa : ∀ n : ℕ, Fields → DerivedH n)
    (SKWstar : Type*) [AddCommGroup SKWstar]
    (setup : Thm23Setup es rho triv cK tors red kappa SKWstar) :
    Finite SKWstar := by
  obtain ⟨m, hm⟩ := setup.red_control hcK
  obtain ⟨τ, hτ⟩ := hKV.exists_tau
  let q := m + setup.errBound
  have hbound : ∀ x : SKWstar, (setup.p ^ q : ℕ) • x = 0 := by
    intro x
    obtain ⟨k, hk⟩ := setup.selmer_p_primary x
    let n := m + k
    have hmn : m ≤ n := by dsimp [n]; omega
    have hkill : (setup.p ^ n : ℕ) • x = 0 := by
      dsimp [n]
      rw [pow_add, Nat.mul_comm, mul_nsmul, hk, nsmul_zero]
    have hnotdiv : ∀ y : DerivedH n, kappa n setup.base ≠ (setup.p ^ m : ℕ) • y := by
      intro y hy
      apply hm n hmn y
      simpa only [setup.kappa_base n] using hy
    exact setup.bound_from_kolyvagin hKV.irreducible_V hnt
      τ hτ
      n m hmn hnotdiv x hkill
  haveI : Finite {x : SKWstar // (setup.p ^ q : ℕ) • x = 0} :=
    setup.selmer_layer_finite q
  apply Finite.of_injective
    (fun x : SKWstar => (⟨x, hbound x⟩ : {x : SKWstar // (setup.p ^ q : ℕ) • x = 0}))
  intro x y h
  exact congrArg Subtype.val h

end Rubin_2_3

end Rubin.EulerSystemsBenchmark
