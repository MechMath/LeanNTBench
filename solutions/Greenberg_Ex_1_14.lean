/- @problem
id:          NT-0206
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.14
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_14.lean
status:      proved
targets:     ex_1_14
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/216
upstream:    https://github.com/EonMath/lean-iwasawa
reviewed_by:
defects:
-/
import Mathlib

/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The tame character, and `e ∣ q - 1` for an abelian extension

Let `B` be a discrete valuation ring with uniformizer `π`, residue field `k = B/𝔪`.  Every ring
automorphism `σ` of `B` sends `π` to another uniformizer, so there is a unique unit
`u_σ ∈ Bˣ` with `σ π = π · u_σ` (`LocalCFT.tameUnit`).  Reducing `u_σ` mod `𝔪` gives the **tame
character**

`θ(σ) = σ(π) / π  mod 𝔪  ∈  kˣ`   (`LocalCFT.tameChar`),

and this file proves the three classical facts about it, *unconditionally and with no class
field theory*:

* `LocalCFT.tameChar_mul`: `θ` is a homomorphism on the inertia group
  `LocalCFT.inertiaAut B = {σ | σ acts trivially on k}`.  (The cocycle identity
  `u_{στ} = u_σ · σ(u_τ)` holds for all `σ`; it becomes multiplicativity exactly when `σ` acts
  trivially on `k`.)
* `LocalCFT.tameChar_conj`: **Frobenius conjugation.**  If `τ` is any automorphism inducing
  `x ↦ x^q` on `k`, then `θ(τστ⁻¹) = θ(σ)^q` for `σ` in the inertia group.
* `LocalCFT.tameChar_pow_sub_one_eq_one`: hence if `τ` *commutes* with `σ` — which is what
  abelianness of the Galois group supplies — then `θ(σ)^{q-1} = 1`.

The payoff is `LocalCFT.orderOf_dvd_sub_one_of_tameChar_injective`:
in an abelian extension whose inertia injects under `θ`, the order of an inertia element
divides `q - 1`, i.e. `e ∣ q - 1` where `q = #k_v` is the residue cardinality of the base.

## What is a hypothesis here, and what is not

Nothing in this file uses local reciprocity, the Artin map, or any completion: the construction
of `θ` and both identities are elementary manipulations of the relation `σ π = π · u_σ` in a
discrete valuation ring.  The one input that is *not* supplied here is the **injectivity** of
`θ` on inertia, which is precisely tameness (`ker θ` is the first ramification group `G₁`, a
pro-`ℓ` group for `ℓ = char k`).  It appears as the explicit hypothesis `hinj` of
`LocalCFT.orderOf_dvd_sub_one_of_tameChar_injective` and is discharged, for automorphisms of
order invertible in `B`, in `Iwasawalib/NumberTheory/LocalCFT/TameInjective.lean`.

Note that the standard textbook form of the character, `σ ↦ σ(π^{1/e})/π^{1/e} ∈ μ_e`, is not
needed: on the inertia group of a *tamely* ramified extension the two agree, and `σ(π)/π`
avoids adjoining an `e`-th root.

## Main definitions

* `LocalCFT.tameUnit`: the unit `u_σ` with `σ π = π · u_σ`.
* `LocalCFT.tameChar`: its residue `θ(σ) ∈ k`, a unit of `k`.
* `LocalCFT.inertiaAut`: the subgroup of `RingAut B` acting trivially on the residue field.

## Main statements

* `LocalCFT.tameUnit_mul`: the cocycle identity `u_{στ} = u_σ · σ(u_τ)`.
* `LocalCFT.tameChar_mul`: `θ` is multiplicative along the inertia group.
* `LocalCFT.tameChar_conj`: `θ(τστ⁻¹) = θ(σ)^q`.
* `LocalCFT.tameChar_pow_sub_one_eq_one`: `θ(σ)^{q-1} = 1` when `τ` and `σ` commute.
* `LocalCFT.orderOf_dvd_sub_one_of_tameChar_injective`: `orderOf σ ∣ q - 1`.
-/

noncomputable section

open IsLocalRing

namespace LocalCFT



variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

def tameUnit {π : B} (hπ : Irreducible π) (σ : RingAut B) : Bˣ :=
  (IsDiscreteValuationRing.associated_of_irreducible (R := B) hπ (hπ.map σ)).choose

theorem mul_tameUnit {π : B} (hπ : Irreducible π) (σ : RingAut B) :
    π * (tameUnit hπ σ : B) = σ π :=
  (IsDiscreteValuationRing.associated_of_irreducible (R := B) hπ (hπ.map σ)).choose_spec

theorem tameUnit_unique {π : B} (hπ : Irreducible π) (σ : RingAut B) {u : Bˣ}
    (hu : π * (u : B) = σ π) : u = tameUnit hπ σ :=
  Units.ext (mul_left_cancel₀ hπ.ne_zero (hu.trans (mul_tameUnit hπ σ).symm))

theorem tameUnit_one {π : B} (hπ : Irreducible π) : tameUnit hπ 1 = 1 :=
  (tameUnit_unique hπ 1 (by simp)).symm

theorem tameUnit_mul {π : B} (hπ : Irreducible π) (σ τ : RingAut B) :
    tameUnit hπ (σ * τ) = tameUnit hπ σ * Units.map (σ : B →+* B).toMonoidHom (tameUnit hπ τ) := by
  refine (tameUnit_unique hπ (σ * τ) ?_).symm
  show π * ((tameUnit hπ σ : B) * σ (tameUnit hπ τ : B)) = σ (τ π)
  rw [← mul_assoc, mul_tameUnit hπ σ, ← map_mul, mul_tameUnit hπ τ]

theorem coe_tameUnit_mul {π : B} (hπ : Irreducible π) (σ τ : RingAut B) :
    ((tameUnit hπ (σ * τ) : B)) = (tameUnit hπ σ : B) * σ (tameUnit hπ τ : B) := by
  rw [tameUnit_mul]; rfl

def tameChar {π : B} (hπ : Irreducible π) (σ : RingAut B) : ResidueField B :=
  residue B (tameUnit hπ σ : B)

theorem isUnit_tameChar {π : B} (hπ : Irreducible π) (σ : RingAut B) :
    IsUnit (tameChar hπ σ) := (tameUnit hπ σ).isUnit.map (residue B)

theorem tameChar_ne_zero {π : B} (hπ : Irreducible π) (σ : RingAut B) :
    tameChar hπ σ ≠ 0 := (isUnit_tameChar hπ σ).ne_zero

theorem tameChar_one {π : B} (hπ : Irreducible π) : tameChar hπ 1 = 1 := by
  simp [tameChar, tameUnit_one]

/-- The cocycle identity at the level of the residue field. -/
theorem tameChar_mul' {π : B} (hπ : Irreducible π) (σ τ : RingAut B) :
    tameChar hπ (σ * τ) = tameChar hπ σ * residue B (σ (tameUnit hπ τ : B)) := by
  rw [tameChar, coe_tameUnit_mul, map_mul]; rfl

/-- If `σ` acts trivially on the residue field then `tameChar` is multiplicative in it. -/
theorem tameChar_mul {π : B} (hπ : Irreducible π) {σ : RingAut B}
    (hσ : ∀ b : B, residue B (σ b) = residue B b) (τ : RingAut B) :
    tameChar hπ (σ * τ) = tameChar hπ σ * tameChar hπ τ := by
  rw [tameChar_mul' hπ σ τ, hσ]; rfl

section Frobenius

variable {π : B} (hπ : Irreducible π) {σ τ : RingAut B} {q : ℕ}

/-- **Frobenius conjugation on the tame character.** -/
theorem tameChar_conj (hσ : ∀ b : B, residue B (σ b) = residue B b)
    (hτ : ∀ b : B, residue B (τ b) = residue B b ^ q) :
    tameChar hπ (τ * σ * τ⁻¹) = tameChar hπ σ ^ q := by
  have hinv : residue B (tameUnit hπ τ : B) * residue B (tameUnit hπ τ⁻¹ : B) ^ q = 1 := by
    have h1 : tameChar hπ (τ * τ⁻¹) = 1 := by rw [mul_inv_cancel, tameChar_one]
    rw [tameChar_mul' hπ τ τ⁻¹, hτ] at h1
    exact h1
  rw [mul_assoc, tameChar_mul' hπ τ (σ * τ⁻¹), coe_tameUnit_mul]
  simp only [map_mul, hτ, hσ, tameChar]
  linear_combination (residue B (tameUnit hπ σ : B)) ^ q * hinv

end Frobenius

/-- The automorphisms acting trivially on the residue field. -/
def inertiaAut (B : Type*) [CommRing B] [IsLocalRing B] : Subgroup (RingAut B) where
  carrier := {σ | ∀ b : B, residue B (σ b) = residue B b}
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  one_mem' _ := rfl
  inv_mem' {a} ha x := by
    conv_rhs => rw [show x = a (a⁻¹ x) from (RingEquiv.apply_symm_apply a x).symm]
    exact (ha (a⁻¹ x)).symm

theorem mem_inertiaAut {B : Type*} [CommRing B] [IsLocalRing B] {σ : RingAut B} :
    σ ∈ inertiaAut B ↔ ∀ b : B, residue B (σ b) = residue B b := Iff.rfl

theorem tameChar_pow {π : B} (hπ : Irreducible π) {σ : RingAut B} (hσ : σ ∈ inertiaAut B)
    (n : ℕ) : tameChar hπ (σ ^ n) = tameChar hπ σ ^ n := by
  induction n with
  | zero => simpa using tameChar_one hπ
  | succ n ih => rw [pow_succ', tameChar_mul hπ hσ, ih, ← pow_succ']

/-- **The tame character of an abelian tamely ramified extension is killed by `q - 1`.** -/
theorem tameChar_pow_sub_one_eq_one {π : B} (hπ : Irreducible π) {σ τ : RingAut B} {q : ℕ}
    (hq : 1 ≤ q) (hσ : σ ∈ inertiaAut B)
    (hτ : ∀ b : B, residue B (τ b) = residue B b ^ q) (hcomm : τ * σ = σ * τ) :
    tameChar hπ σ ^ (q - 1) = 1 := by
  have hconj : τ * σ * τ⁻¹ = σ := by rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have key : tameChar hπ σ = tameChar hπ σ ^ q := by
    conv_lhs => rw [← hconj]
    exact tameChar_conj hπ hσ hτ
  have hne : tameChar hπ σ ≠ 0 := tameChar_ne_zero hπ σ
  have hsplit : tameChar hπ σ ^ q = tameChar hπ σ * tameChar hπ σ ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at key
  exact (mul_eq_left₀ hne).1 key.symm

/-- **`e ∣ q - 1`, in the form `orderOf σ ∣ q - 1`.** -/
theorem orderOf_dvd_sub_one_of_tameChar_injective {π : B} (hπ : Irreducible π)
    {σ τ : RingAut B} {q : ℕ} (hq : 1 ≤ q) (hσ : σ ∈ inertiaAut B)
    (hτ : ∀ b : B, residue B (τ b) = residue B b ^ q) (hcomm : τ * σ = σ * τ)
    (hinj : ∀ g ∈ inertiaAut B, tameChar hπ g = 1 → g = 1) :
    orderOf σ ∣ q - 1 := by
  refine orderOf_dvd_of_pow_eq_one (hinj _ (Subgroup.pow_mem _ hσ _) ?_)
  rw [tameChar_pow hπ hσ]
  exact tameChar_pow_sub_one_eq_one hπ hq hσ hτ hcomm

end LocalCFT

/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Tameness makes the tame character injective, and `e ∣ q - 1` unconditionally

`Iwasawalib/NumberTheory/LocalCFT/TameCharacter.lean` builds the tame character
`θ(σ) = σ(π)/π mod 𝔪` of a discrete valuation ring `B` and proves `θ(σ)^{q-1} = 1` whenever
`σ` lies in the inertia group and commutes with an automorphism inducing `x ↦ x^q` on the
residue field.  What was left there as a hypothesis is the **injectivity of `θ`**, i.e.
tameness.  This file proves it, with no completion, no monogenicity and no class field theory.

## The argument

Let `σ` be an automorphism of `B` acting trivially on the residue field `k`, with `σ^n = 1` and
`n` invertible in `B` — the tameness hypothesis, since `n` is invertible exactly when it is
prime to `char k`.  Suppose `θ(σ) = 1`.

* *A `σ`-fixed uniformizer exists.*  Put `ϖ = ∑_{i<n} σ^i(π)`.  Then `σ ϖ = ϖ` because the sum
  is over a full orbit (`LocalCFT.sum_orbit_fixed`), and `ϖ = π · c` with
  `c = ∑_{i<n} u_{σ^i}` of residue `∑_{i<n} θ(σ)^i = n ≠ 0`, so `c` is a unit and `ϖ` is again
  a uniformizer (`LocalCFT.exists_irreducible_fixed`).
* *`B` is approximated by the fixed ring.*  Averaging, `a = n⁻¹ ∑_{i<n} σ^i(b)` is `σ`-fixed and
  congruent to `b` mod `𝔪` (`LocalCFT.exists_fixed_sub_mem_maximalIdeal`); iterating along the
  `σ`-fixed uniformizer gives, for every `k`, a `σ`-fixed `a` with `b - a ∈ (ϖ^k)`
  (`LocalCFT.exists_fixed_sub_eq_pow_mul`).
* *Conclusion.*  Then `σ b - b = σ(b-a) - (b-a) ∈ 𝔪^k` for every `k`, and `⋂ₖ 𝔪^k = 0` by
  Krull's intersection theorem, so `σ = 1` (`LocalCFT.eq_one_of_tameChar_eq_one`).

Note that the usual proof — `ker θ = G₁` is a pro-`ℓ` group, by embedding `Gᵢ/Gᵢ₊₁` into the
additive group of `k` — needs `B` monogenic over the base, hence a completeness or perfectness
hypothesis.  The argument above needs neither: it replaces the whole higher filtration by one
averaging step plus Krull separatedness.

## Main statements

* `LocalCFT.exists_irreducible_fixed`: a `σ`-fixed uniformizer, when `θ(σ) = 1`.
* `LocalCFT.eq_one_of_tameChar_eq_one`: **`θ` is injective on tame inertia.**
* `LocalCFT.orderOf_dvd_sub_one`: **`e ∣ q - 1`**, with no hypothesis beyond tameness, the
  inertia condition, and the existence of a commuting `q`-Frobenius.  Unconditional: this file
  has no `sorry` and no axiom beyond the Lean standard three.
-/

noncomputable section

open IsLocalRing

namespace LocalCFT

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]


omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem sum_orbit_fixed {σ : RingAut B} {n : ℕ} (hn : σ ^ n = 1) (x : B) :
    σ (∑ i ∈ Finset.range n, (σ ^ i) x) = ∑ i ∈ Finset.range n, (σ ^ i) x := by
  rw [map_sum]
  have hstep : ∀ i : ℕ, σ ((σ ^ i) x) = (σ ^ (i + 1)) x := fun i => by rw [pow_succ']; rfl
  simp only [hstep]
  have h1 := Finset.sum_range_succ' (fun i => (σ ^ i) x) n
  have h2 := Finset.sum_range_succ (fun i => (σ ^ i) x) n
  have h3 : (σ ^ n) x = x := by rw [hn]; rfl
  simp only [pow_zero] at h1
  rw [h3] at h2
  rw [h2, show (1 : RingAut B) x = x from rfl] at h1
  exact (add_right_cancel h1).symm

theorem map_natCast_inv {σ : RingAut B} {n : ℕ} (hu : IsUnit ((n : ℕ) : B)) :
    σ ((hu.unit⁻¹ : Bˣ) : B) = ((hu.unit⁻¹ : Bˣ) : B) := by
  have h : ((hu.unit⁻¹ : Bˣ) : B) * (n : B) = 1 := by
    simp
  have h2 : σ ((hu.unit⁻¹ : Bˣ) : B) * (n : B) = 1 := by
    have := congrArg σ h
    rwa [map_mul, map_natCast, map_one] at this
  have hn0 : (n : B) ≠ 0 := hu.ne_zero
  exact mul_right_cancel₀ hn0 (h2.trans h.symm)

theorem exists_fixed_sub_mem_maximalIdeal {σ : RingAut B} (hσ : σ ∈ inertiaAut B) {n : ℕ}
    (hn : σ ^ n = 1) (hu : IsUnit ((n : ℕ) : B)) (b : B) :
    ∃ a : B, σ a = a ∧ b - a ∈ maximalIdeal B := by
  set c : B := ((hu.unit⁻¹ : Bˣ) : B) with hc
  refine ⟨c * ∑ i ∈ Finset.range n, (σ ^ i) b, ?_, ?_⟩
  · rw [map_mul, map_natCast_inv hu, sum_orbit_fixed hn]
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    show residue B (b - c * _) = 0
    rw [map_sub, sub_eq_zero, map_mul, map_sum]
    have hres : ∀ i ∈ Finset.range n, residue B ((σ ^ i) b) = residue B b := fun i _ =>
      (Subgroup.pow_mem _ hσ i) b
    rw [Finset.sum_congr rfl hres, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcn : residue B c * (n : ResidueField B) = 1 := by
      have h : c * (n : B) = 1 := by simp [hc]
      have := congrArg (residue B) h
      rwa [map_mul, map_natCast, map_one] at this
    rw [← mul_assoc, hcn, one_mul]

theorem exists_irreducible_fixed {π : B} (hπ : Irreducible π) {σ : RingAut B}
    (hσ : σ ∈ inertiaAut B) {n : ℕ} (hn : σ ^ n = 1) (hu : IsUnit ((n : ℕ) : B))
    (hθ : tameChar hπ σ = 1) :
    ∃ ϖ : B, Irreducible ϖ ∧ σ ϖ = ϖ := by
  set c : B := ∑ i ∈ Finset.range n, ((tameUnit hπ (σ ^ i) : Bˣ) : B) with hcdef
  have hsum : ∑ i ∈ Finset.range n, (σ ^ i) π = π * c := by
    rw [hcdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_tameUnit hπ (σ ^ i)).symm
  have hresc : residue B c = (n : ResidueField B) := by
    rw [hcdef, map_sum]
    have : ∀ i ∈ Finset.range n, residue B ((tameUnit hπ (σ ^ i) : Bˣ) : B) = 1 := by
      intro i _
      rw [show residue B ((tameUnit hπ (σ ^ i) : Bˣ) : B) = tameChar hπ (σ ^ i) from rfl,
        tameChar_pow hπ hσ, hθ, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcunit : IsUnit c := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
    have h0 : (n : ResidueField B) = 0 := by
      rw [← hresc]; exact hmem
    refine (hu.map (residue B)).ne_zero ?_
    rw [map_natCast]
    exact h0
  refine ⟨π * c, ?_, ?_⟩
  · exact (associated_mul_unit_right π c hcunit).irreducible hπ
  · rw [← hsum, sum_orbit_fixed hn]

theorem exists_fixed_sub_eq_pow_mul {ϖ : B} (hϖ : Irreducible ϖ) {σ : RingAut B}
    (hσ : σ ∈ inertiaAut B) {n : ℕ} (hn : σ ^ n = 1) (hu : IsUnit ((n : ℕ) : B))
    (hfix : σ ϖ = ϖ) : ∀ (k : ℕ) (b : B), ∃ a : B, σ a = a ∧ ∃ y : B, b - a = ϖ ^ k * y := by
  intro k
  induction k with
  | zero => exact fun b => ⟨0, map_zero σ, b, by simp⟩
  | succ k ih =>
    intro b
    obtain ⟨a₀, ha₀, hb₀⟩ := exists_fixed_sub_mem_maximalIdeal hσ hn hu b
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hb₀
    obtain ⟨d, hd⟩ := hb₀
    obtain ⟨a₁, ha₁, y, hy⟩ := ih d
    refine ⟨a₀ + ϖ * a₁, by rw [map_add, map_mul, ha₀, ha₁, hfix], y, ?_⟩
    have : b - (a₀ + ϖ * a₁) = ϖ * (d - a₁) := by linear_combination -hd
    rw [this, hy, pow_succ']
    ring

/-- **Tame injectivity.**  An automorphism of a discrete valuation ring which acts trivially on
the residue field, has finite order invertible in the ring, and has trivial tame character, is
the identity. -/
theorem eq_one_of_tameChar_eq_one {π : B} (hπ : Irreducible π) {σ : RingAut B}
    (hσ : σ ∈ inertiaAut B) {n : ℕ} (hn : σ ^ n = 1) (hu : IsUnit ((n : ℕ) : B))
    (hθ : tameChar hπ σ = 1) : σ = 1 := by
  obtain ⟨ϖ, hϖ, hfix⟩ := exists_irreducible_fixed hπ hσ hn hu hθ
  have hbot : (⨅ k : ℕ, (maximalIdeal B) ^ k) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  refine RingEquiv.ext fun b => ?_
  have hmem : ∀ k : ℕ, σ b - b ∈ (maximalIdeal B) ^ k := by
    intro k
    obtain ⟨a, ha, y, hy⟩ := exists_fixed_sub_eq_pow_mul hϖ hσ hn hu hfix k b
    have hkey : σ b - b = ϖ ^ k * (σ y - y) := by
      have h1 : σ (b - a) = σ b - a := by rw [map_sub, ha]
      have h2 : σ (b - a) = ϖ ^ k * σ y := by rw [hy, map_mul, map_pow, hfix]
      have h3 : σ b - a = ϖ ^ k * σ y := h1.symm.trans h2
      linear_combination h3 - hy
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨σ y - y, by rw [hkey]; ring⟩
  have hin : σ b - b ∈ (⨅ k : ℕ, (maximalIdeal B) ^ k) := Ideal.mem_iInf.2 hmem
  rw [hbot] at hin
  have h0 : σ b - b = 0 := by simpa using hin
  rw [show (1 : RingAut B) b = b from rfl, ← sub_eq_zero]
  exact h0

/-- **`e ∣ q - 1` for an abelian, tamely ramified situation.** -/
theorem orderOf_dvd_sub_one {π : B} (hπ : Irreducible π) {σ τ : RingAut B}
    (hσ : σ ∈ inertiaAut B) {n : ℕ} (hn : σ ^ n = 1) (hu : IsUnit ((n : ℕ) : B))
    {q : ℕ} (hq : 1 ≤ q) (hτ : ∀ b : B, residue B (τ b) = residue B b ^ q)
    (hcomm : τ * σ = σ * τ) : orderOf σ ∣ q - 1 := by
  refine orderOf_dvd_of_pow_eq_one ?_
  refine eq_one_of_tameChar_eq_one hπ (Subgroup.pow_mem _ hσ _) (n := n) ?_ hu ?_
  · rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
  · rw [tameChar_pow hπ hσ]
    exact tameChar_pow_sub_one_eq_one hπ hq hσ hτ hcomm

end LocalCFT



set_option autoImplicit false

namespace NT0206InertiaRestriction


open scoped Classical Pointwise

variable {K L : Type*} [Field K] [Field L]

def comapRingHom (A : ValuationSubring L) (f : K →+* L) :
    (A.comap f) →+* A :=
  (f.comp (A.comap f).subtype).codRestrict A fun x => x.2

instance comapRingHom_isLocal (A : ValuationSubring L) (f : K →+* L) :
    IsLocalHom (comapRingHom A f) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hn
  have hsource : x ∈ IsLocalRing.maximalIdeal (A.comap f) :=
    (IsLocalRing.mem_maximalIdeal x).mpr hn
  have h : (x : K) ∈ (A.comap f).nonunits :=
    (A.comap f).coe_mem_nonunits_iff.mpr hsource
  have htarget : (comapRingHom A f x) ∈ IsLocalRing.maximalIdeal A := by
    apply A.coe_mem_nonunits_iff.mp
    rw [ValuationSubring.mem_nonunits_iff_or] at h ⊢
    rcases h with hzero | hinv
    · exact Or.inl (by simp [comapRingHom, hzero])
    · exact Or.inr (by simp only [ValuationSubring.mem_comap, map_inv₀] at hinv ⊢; exact hinv)
  exact (IsLocalRing.mem_maximalIdeal _).mp htarget hx

theorem residue_map_injective (A : ValuationSubring L) (f : K →+* L) :
    Function.Injective (IsLocalRing.ResidueField.map (comapRingHom A f)) := by
  exact (IsLocalRing.ResidueField.map (comapRingHom A f)).injective

theorem ringChar_residue_comap (A : ValuationSubring L) (f : K →+* L) :
    ringChar (IsLocalRing.ResidueField (A.comap f)) =
      ringChar (IsLocalRing.ResidueField A) := by
  letI : Algebra (IsLocalRing.ResidueField (A.comap f))
      (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map (comapRingHom A f)).toAlgebra
  exact Algebra.ringChar_eq _ _

section Restrict

variable (F : Type*) [Field F] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [Normal F K]

theorem decomposition_restrict (A : ValuationSubring L)
    (σ : L ≃ₐ[F] L) (hσ : σ ∈ A.decompositionSubgroup F) :
    AlgEquiv.restrictNormalHom K σ ∈
      (A.comap (algebraMap K L)).decompositionSubgroup F := by
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  simp only [ValuationSubring.mem_comap]
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [ValuationSubring.mem_comap]
  simp only [AlgEquiv.smul_def]
  have hcomm : (algebraMap K L) (((AlgEquiv.restrictNormalHom K) σ)⁻¹ x) =
      σ⁻¹ ((algebraMap K L) x) := by
    have hh : σ ((algebraMap K L) (((AlgEquiv.restrictNormalHom K) σ)⁻¹ x)) =
        (algebraMap K L) x := by
      rw [← AlgEquiv.restrictNormal_commutes σ K
        (((AlgEquiv.restrictNormalHom K) σ)⁻¹ x)]
      simp [AlgEquiv.restrictNormalHom]
    calc
      (algebraMap K L) (((AlgEquiv.restrictNormalHom K) σ)⁻¹ x) =
          σ⁻¹ (σ ((algebraMap K L) (((AlgEquiv.restrictNormalHom K) σ)⁻¹ x))) := by simp
      _ = σ⁻¹ ((algebraMap K L) x) := by rw [hh]
  rw [hcomm]
  have hA : σ • A = A := MulAction.mem_stabilizer_iff.mp hσ
  calc
    σ⁻¹ ((algebraMap K L) x) ∈ A ↔ (algebraMap K L) x ∈ σ • A := by
      simpa only [AlgEquiv.smul_def] using
        (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
          (g := σ) (S := A) (x := (algebraMap K L) x)).symm
    _ ↔ (algebraMap K L) x ∈ A := by rw [hA]

theorem inertia_restrict (A : ValuationSubring L)
    (σ : L ≃ₐ[F] L)
    (hσ : σ ∈ (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype) :
    (AlgEquiv.restrictNormalHom K) σ ∈
      ((A.comap (algebraMap K L)).inertiaSubgroup F).map
        ((A.comap (algebraMap K L)).decompositionSubgroup F).subtype := by
  obtain ⟨g, hg, rfl⟩ := hσ
  let B := A.comap (algebraMap K L)
  let d : B.decompositionSubgroup F :=
    ⟨(AlgEquiv.restrictNormalHom K) g.1, decomposition_restrict F A g.1 g.2⟩
  change d.1 ∈ (B.inertiaSubgroup F).map (B.decompositionSubgroup F).subtype
  refine ⟨d, ?_, rfl⟩
  change (MulSemiringAction.toRingAut (A.decompositionSubgroup F)
    (IsLocalRing.ResidueField A)) g = 1 at hg
  change (MulSemiringAction.toRingAut (B.decompositionSubgroup F)
    (IsLocalRing.ResidueField B)) d = 1
  apply RingEquiv.ext
  intro z
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
  let e := comapRingHom A (algebraMap K L)
  have heq (b : B) : e (d • b) = g • e b := by
    apply Subtype.ext
    simpa only [e, comapRingHom, RingHom.codRestrict_apply, RingHom.comp_apply,
      AlgEquiv.smul_def] using
      (AlgEquiv.restrictNormal_commutes (g : L ≃ₐ[F] L) K (b : K))
  apply residue_map_injective A (algebraMap K L)
  change IsLocalRing.ResidueField.map e
    (d • IsLocalRing.residue B b) =
    IsLocalRing.ResidueField.map e (IsLocalRing.residue B b)
  rw [← IsLocalRing.ResidueField.residue_smul, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue, heq, IsLocalRing.ResidueField.residue_smul]
  have hh := congrArg
    (fun h : RingAut (IsLocalRing.ResidueField A) =>
      h (IsLocalRing.residue A (e b))) hg
  simpa using hh

theorem map_inertia_le (A : ValuationSubring L) :
    ((A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype).map
      (AlgEquiv.restrictNormalHom K) ≤
    ((A.comap (algebraMap K L)).inertiaSubgroup F).map
      ((A.comap (algebraMap K L)).decompositionSubgroup F).subtype := by
  rintro σ ⟨τ, hτ, rfl⟩
  exact inertia_restrict F A τ hτ

end Restrict

section FiniteLayersSeparate

variable (F : Type*) [Field F] [Algebra F L] [IsGalois F L]

theorem eq_one_of_finite_restrictions (σ : L ≃ₐ[F] L)
    (h : ∀ E : FiniteGaloisIntermediateField F L,
      (AlgEquiv.restrictNormalHom E) σ = 1) : σ = 1 := by
  apply AlgEquiv.ext
  intro x
  let E := FiniteGaloisIntermediateField.adjoin F {x}
  have hx : x ∈ (E : IntermediateField F L) :=
    (FiniteGaloisIntermediateField.subset_adjoin F {x}) (by simp)
  have he : (((AlgEquiv.restrictNormalHom E) σ) (⟨x, hx⟩ : E) : L) = x := by
    rw [h E]
    rfl
  have hc := AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩
  exact hc.symm.trans he

theorem inertia_eq_bot_of_finite_layers (A : ValuationSubring L)
    (h : ∀ E : FiniteGaloisIntermediateField F L,
      ((A.comap (algebraMap E L)).inertiaSubgroup F).map
        ((A.comap (algebraMap E L)).decompositionSubgroup F).subtype = ⊥) :
    (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype = ⊥ := by
  apply le_antisymm _ bot_le
  intro σ hσ
  rw [Subgroup.mem_bot]
  apply eq_one_of_finite_restrictions F σ
  intro E
  have hres := inertia_restrict F A σ hσ (K := E)
  rw [h E] at hres
  exact hres

end FiniteLayersSeparate

section FinitePQuotients

private theorem finite_image_p_group (p : ℕ) [Fact p.Prime]
    (H : Type*) [Group H] [Finite H]
    (f : Multiplicative ℤ_[p] →* H) (z : Multiplicative ℤ_[p]) :
    ∃ k : ℕ, (f z) ^ (p ^ k) = 1 := by
  let N := Nat.card H
  have hN : N ≠ 0 := Nat.card_pos.ne'
  obtain ⟨k, m, hm, hNm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hN p (Fact.out : p.Prime).ne_one
  have hunit : IsUnit (m : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm))
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], m • w = Multiplicative.toAdd z := by
    obtain ⟨u, hu⟩ := hunit
    refine ⟨(↑(u⁻¹) : ℤ_[p]) * Multiplicative.toAdd z, ?_⟩
    rw [nsmul_eq_mul, ← hu, ← mul_assoc]
    simp
  have hz : z = (Multiplicative.ofAdd w) ^ m := by
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_pow] using hw.symm
  refine ⟨k, ?_⟩
  rw [hz, map_pow, ← pow_mul, mul_comm]
  have hzero : (f (Multiplicative.ofAdd w)) ^ N = 1 := pow_card_eq_one'
  simpa only [hNm] using hzero

theorem finite_layer_aut_p_power (p : ℕ) [Fact p.Prime]
    (F L : Type*) [Field F] [Field L] [Algebra F L] [IsGalois F L]
    (γ : (L ≃ₐ[F] L) ≃* Multiplicative ℤ_[p])
    (E : FiniteGaloisIntermediateField F L) (σ : E ≃ₐ[F] E) :
    ∃ k : ℕ, σ ^ (p ^ k) = 1 := by
  letI : Finite (E ≃ₐ[F] E) :=
    inferInstance
  let r : Multiplicative ℤ_[p] →* (E ≃ₐ[F] E) :=
    (AlgEquiv.restrictNormalHom E).comp γ.symm.toMonoidHom
  obtain ⟨τ, hτ⟩ :=
    (AlgEquiv.restrictNormalHom_surjective
      (K₁ := E) (E := L) (F := F)) σ
  obtain ⟨k, hk⟩ := finite_image_p_group p _ r (γ τ)
  refine ⟨k, ?_⟩
  simpa [r, hτ] using hk

theorem inertia_eq_bot_of_uniform_exponent
    (p : ℕ) [Fact p.Prime]
    (F L : Type*) [Field F] [Field L] [Algebra F L] [IsGalois F L]
    (γ : (L ≃ₐ[F] L) ≃* Multiplicative ℤ_[p])
    (A : ValuationSubring L) (B : ℕ) (hB : B ≠ 0)
    (h : ∀ E : FiniteGaloisIntermediateField F L,
      ∀ σ ∈ ((A.comap (algebraMap E L)).inertiaSubgroup F).map
        ((A.comap (algebraMap E L)).decompositionSubgroup F).subtype,
      σ ^ B = 1) :
    (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype = ⊥ := by
  apply le_antisymm _ bot_le
  intro σ hσ
  rw [Subgroup.mem_bot]
  have hp : σ ^ B = 1 := by
    apply eq_one_of_finite_restrictions F
    intro E
    have hmem := inertia_restrict F A σ hσ (K := E)
    have hh := h E ((AlgEquiv.restrictNormalHom E) σ) hmem
    simpa only [map_pow, map_one] using hh
  have hz : B • Multiplicative.toAdd (γ σ) = 0 := by
    simpa only [← toAdd_pow, map_pow, map_one] using
      congrArg Multiplicative.toAdd (congrArg γ hp)
  have hz0 : Multiplicative.toAdd (γ σ) = 0 :=
    (nsmul_eq_zero_iff_right hB).mp hz
  apply γ.injective
  apply Multiplicative.toAdd.injective
  simpa only [map_one] using hz0

end FinitePQuotients

end NT0206InertiaRestriction


/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from `Iwasawalib/NumberTheory/LocalCFT/ResidueFrobenius.lean`.
-/


set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Pointwise

namespace NT0206FrobeniusQuotient

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E]

private instance finiteQuotient (Q : Ideal (𝓞 E)) (hQ : Q ≠ ⊥) [Q.IsPrime] :
    Finite (𝓞 E ⧸ Q) := by
  have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ inferInstance
  infer_instance

noncomputable def arithFrobAtAt (Q : Ideal (𝓞 E)) (hQ : Q ≠ ⊥) [Q.IsPrime] :
    E ≃ₐ[F] E := by
  letI : Finite (𝓞 E ⧸ Q) := finiteQuotient Q hQ
  exact arithFrobAt (𝓞 F) (E ≃ₐ[F] E) Q

theorem arithFrobAtAt_mem_stabilizer (Q : Ideal (𝓞 E)) (hQ : Q ≠ ⊥) [Q.IsPrime] :
    arithFrobAtAt (F := F) Q hQ ∈ MulAction.stabilizer (E ≃ₐ[F] E) Q := by
  letI : Finite (𝓞 E ⧸ Q) := finiteQuotient Q hQ
  let σ := arithFrobAt (𝓞 F) (E ≃ₐ[F] E) Q
  have hInv : σ⁻¹ ∈ MulAction.stabilizer (E ≃ₐ[F] E) Q := by
    change σ⁻¹ • Q = Q
    rw [Ideal.pointwise_smul_eq_comap]
    exact (IsArithFrobAt.arithFrobAt (𝓞 F) (E ≃ₐ[F] E) Q).comap_eq
  simpa only [inv_inv] using (MulAction.stabilizer (E ≃ₐ[F] E) Q).inv_mem hInv

theorem arithFrobAt_residue_pow (Q : Ideal (𝓞 E)) (hQ : Q ≠ ⊥) [Q.IsPrime]
    (x : 𝓞 E) :
    Ideal.Quotient.mk Q
        ((arithFrobAtAt (F := F) Q hQ) • x) =
      (Ideal.Quotient.mk Q x) ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) := by
  letI : Finite (𝓞 E ⧸ Q) := finiteQuotient Q hQ
  change Ideal.Quotient.mk Q ((arithFrobAt (𝓞 F) (E ≃ₐ[F] E) Q) • x) = _
  exact (IsArithFrobAt.arithFrobAt (𝓞 F) (E ≃ₐ[F] E) Q).mk_apply x

end NT0206FrobeniusQuotient



set_option autoImplicit false

open IsLocalRing

namespace NT0206ResidueTransfer

variable {E : Type*} [Field E]
  (R : Subring E) [IsDomain R] [IsFractionRing R E]
  (q : Ideal R) [q.IsPrime] (A : ValuationSubring E)

noncomputable def localRingEquiv
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) :
    A ≃+* (LocalSubring.ofPrime R q).toSubring :=
  RingEquiv.subringCongr (congrArg LocalSubring.toSubring h)

noncomputable def residueEquiv
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) :
    ResidueField A ≃+* ResidueField (LocalSubring.ofPrime R q).toSubring := by
  let e := localRingEquiv R q A h
  letI : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  letI : IsLocalHom e.symm.toRingHom :=
    IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
  let f := ResidueField.map e.toRingHom
  refine RingEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  refine ⟨residue A (e.symm x), ?_⟩
  change ResidueField.map e.toRingHom (residue A (e.symm x)) = _
  rw [ResidueField.map_residue]
  change residue (LocalSubring.ofPrime R q).toSubring (e (e.symm x)) = _
  rw [e.apply_symm_apply]

noncomputable def quotientEquivResidueField [q.IsMaximal]
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) :
    (R ⧸ q) ≃+* ResidueField A := by
  let eLoc := (LocalSubring.ofPrimeEquiv R q).toRingEquiv
  letI : IsLocalHom eLoc.toRingHom :=
    IsLocalHom.of_surjective eLoc.toRingHom eLoc.surjective
  let fLoc := ResidueField.map eLoc.toRingHom
  have hfLoc : Function.Bijective fLoc := by
    refine ⟨fLoc.injective, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    refine ⟨residue (Localization.AtPrime q) (eLoc.symm x), ?_⟩
    change ResidueField.map eLoc.toRingHom _ = _
    rw [ResidueField.map_residue]
    change residue (LocalSubring.ofPrime R q).toSubring (eLoc (eLoc.symm x)) = _
    rw [eLoc.apply_symm_apply]
  let eQuot : (R ⧸ q) ≃+* q.ResidueField :=
    RingEquiv.ofBijective (algebraMap (R ⧸ q) q.ResidueField)
      (q.bijective_algebraMap_quotient_residueField)
  exact eQuot.trans (RingEquiv.ofBijective fLoc hfLoc) |>.trans
    (residueEquiv R q A h).symm

noncomputable def integerMap
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) : R →+* A :=
  (localRingEquiv R q A h).symm.toRingHom.comp
    (algebraMap R (LocalSubring.ofPrime R q).toSubring)

theorem integerMap_coe
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) (x : R) :
    ((integerMap R q A h x : A) : E) = x := by
  rfl

theorem quotientEquivResidueField_mk [q.IsMaximal]
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) (x : R) :
    quotientEquivResidueField R q A h (Ideal.Quotient.mk q x) =
      residue A (integerMap R q A h x) := by
  let eLoc := (LocalSubring.ofPrimeEquiv R q).toRingEquiv
  letI : IsLocalHom eLoc.toRingHom :=
    IsLocalHom.of_surjective eLoc.toRingHom eLoc.surjective
  apply (residueEquiv R q A h).injective
  simp [quotientEquivResidueField, residueEquiv, integerMap,
    Ideal.algebraMap_quotient_residueField_mk,
    IsLocalRing.ResidueField.map_residue]
  change ResidueField.map (LocalSubring.ofPrimeEquiv R q).toRingEquiv.toRingHom
      (residue (Localization.AtPrime q) (algebraMap R (Localization.AtPrime q) x)) = _
  rw [ResidueField.map_residue]
  congr 1
  exact (LocalSubring.ofPrimeEquiv R q).commutes x

theorem residue_integerMap_surjective [q.IsMaximal]
    (h : A.toLocalSubring = LocalSubring.ofPrime R q) (y : ResidueField A) :
    ∃ x : R, y = residue A (integerMap R q A h x) := by
  obtain ⟨z, hz⟩ := (quotientEquivResidueField R q A h).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, hz ▸ quotientEquivResidueField_mk R q A h x⟩

end NT0206ResidueTransfer

namespace NT0206ResidueTransfer

noncomputable def numberFieldQuotientEquiv
    {E : Type*} [Field E] [NumberField E]
    (A : ValuationSubring E) (q : Ideal (integralClosure ℤ E).toSubring)
    [q.IsPrime] [q.IsMaximal]
    (hloc : A.toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring q) :
    (NumberField.RingOfIntegers E ⧸ q) ≃+* ResidueField A := by
  letI : IsFractionRing ((integralClosure ℤ E).toSubring) E :=
    inferInstanceAs (IsFractionRing (NumberField.RingOfIntegers E) E)
  exact quotientEquivResidueField (integralClosure ℤ E).toSubring q A hloc

theorem numberField_residue_surjective
    {E : Type*} [Field E] [NumberField E]
    (A : ValuationSubring E) (q : Ideal (integralClosure ℤ E).toSubring)
    [q.IsPrime] [q.IsMaximal]
    (hloc : A.toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring q)
    (y : ResidueField A) :
    ∃ x : NumberField.RingOfIntegers E, ∃ hx : (x : E) ∈ A,
      y = residue A (⟨x, hx⟩ : A) := by
  letI : IsFractionRing ((integralClosure ℤ E).toSubring) E :=
    inferInstanceAs (IsFractionRing (NumberField.RingOfIntegers E) E)
  obtain ⟨x, hx⟩ := residue_integerMap_surjective
    (integralClosure ℤ E).toSubring q A hloc y
  have hmem : (x : E) ∈ A := by
    rw [← integerMap_coe (integralClosure ℤ E).toSubring q A hloc x]
    exact (integerMap (integralClosure ℤ E).toSubring q A hloc x).property
  refine ⟨x, hmem, ?_⟩
  convert hx using 2

theorem numberField_frobenius_residue
    {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]
    (A : ValuationSubring E) (q : Ideal (integralClosure ℤ E).toSubring)
    [q.IsPrime] [q.IsMaximal]
    (hloc : A.toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring q)
    (d : A.decompositionSubgroup F) (Q : ℕ)
    (hFrob : ∀ x : NumberField.RingOfIntegers E,
      Ideal.Quotient.mk q ((d : E ≃ₐ[F] E) • x) =
        (Ideal.Quotient.mk q x) ^ Q) :
    ∀ b : A, residue A (d • b) = (residue A b) ^ Q := by
  intro b
  obtain ⟨x, hx, heq⟩ := numberField_residue_surjective A q hloc (residue A b)
  letI : IsFractionRing ((integralClosure ℤ E).toSubring) E :=
    inferInstanceAs (IsFractionRing (NumberField.RingOfIntegers E) E)
  have hmap :
      d • (⟨x, hx⟩ : A) =
        integerMap (integralClosure ℤ E).toSubring q A hloc
          ((d : E ≃ₐ[F] E) • x) := by
    apply Subtype.ext
    rfl
  have hres := congrArg (fun z : ResidueField A => d • z) heq
  have hres' : residue A (d • b) = residue A (d • (⟨x, hx⟩ : A)) := by
    simpa only [IsLocalRing.ResidueField.residue_smul] using hres
  rw [hres']
  rw [hmap, ← quotientEquivResidueField_mk, hFrob, map_pow,
    quotientEquivResidueField_mk]
  exact heq.symm ▸ rfl

end NT0206ResidueTransfer



set_option autoImplicit false

open IsLocalRing
open NumberField


namespace NT0206ValuationBridge

open scoped Pointwise

variable (E : Type*) [Field E] [Algebra ℚ E] [NumberField E]

private theorem integers_le (A : ValuationSubring E) :
    (integralClosure ℤ E).toSubring ≤ A.toSubring := by
  letI : IsIntegrallyClosedIn A.toSubring E :=
    inferInstanceAs (IsIntegrallyClosedIn A E)
  apply Subring.integralClosure_le_iff.mpr
  intro z
  simpa using A.intCast_mem z

private noncomputable def primeOfValuation (A : ValuationSubring E) :
    Ideal ((integralClosure ℤ E).toSubring) := by
  let hR : (integralClosure ℤ E).toSubring ≤ A.toSubring := integers_le E A
  exact (IsLocalRing.maximalIdeal A).comap (Subring.inclusion hR)

private instance primeOfValuation_isPrime (A : ValuationSubring E) :
    (primeOfValuation E A).IsPrime := by
  unfold primeOfValuation
  infer_instance

private theorem ofPrime_le_valuation (A : ValuationSubring E) :
    LocalSubring.ofPrime (integralClosure ℤ E).toSubring (primeOfValuation E A) ≤
      A.toLocalSubring := by
  letI : (primeOfValuation E A).IsPrime := primeOfValuation_isPrime E A
  letI : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  rw [LocalSubring.le_def]
  let hR : (integralClosure ℤ E).toSubring ≤ A.toSubring := integers_le E A
  have hden : ∀ x : (primeOfValuation E A).primeCompl,
      IsUnit (Subring.inclusion hR x.1) := by
    intro x
    apply (IsLocalRing.notMem_maximalIdeal).mp
    intro hx
    exact x.2 hx
  let g : Localization.AtPrime (primeOfValuation E A) →+* A :=
    IsLocalization.lift (M := (primeOfValuation E A).primeCompl) hden
  let e := LocalSubring.ofPrimeEquiv (integralClosure ℤ E).toSubring
    (primeOfValuation E A)
  let f : (LocalSubring.ofPrime (integralClosure ℤ E).toSubring
      (primeOfValuation E A)).toSubring →+* A := g.comp e.symm.toRingHom
  have hcomp : A.subtype.comp g =
      (LocalSubring.ofPrime (integralClosure ℤ E).toSubring
        (primeOfValuation E A)).toSubring.subtype.comp e.toRingHom := by
    apply IsLocalization.ringHom_ext (primeOfValuation E A).primeCompl
    ext x
    change ((g ((algebraMap (integralClosure ℤ E).toSubring
      (Localization.AtPrime (primeOfValuation E A))) x) : A) : E) =
      ((e ((algebraMap (integralClosure ℤ E).toSubring
        (Localization.AtPrime (primeOfValuation E A))) x) :
        (LocalSubring.ofPrime (integralClosure ℤ E).toSubring
          (primeOfValuation E A)).toSubring) : E)
    rw [e.commutes]
    have hh : g ((algebraMap (integralClosure ℤ E).toSubring
        (Localization.AtPrime (primeOfValuation E A))) x) =
        Subring.inclusion hR x := by
      exact congrArg (fun h : (integralClosure ℤ E).toSubring →+* A => h x)
        (IsLocalization.lift_comp hden)
    rw [hh]
    rfl
  have hf : ∀ x, (f x : E) = x := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    have hh := congrArg (fun h : Localization.AtPrime (primeOfValuation E A) →+* E => h y) hcomp
    change ((g (e.symm (e y)) : A) : E) = (e y : E)
    rw [e.symm_apply_apply]
    exact hh
  have hgLocal : IsLocalHom g := by
    apply ((local_hom_TFAE g).out 2 0).mp
    have hq : (primeOfValuation E A).map (Subring.inclusion hR) ≤
        IsLocalRing.maximalIdeal A := by
      unfold primeOfValuation
      exact Ideal.map_comap_le
    have hloc : (primeOfValuation E A).map
        (algebraMap (integralClosure ℤ E).toSubring
          (Localization.AtPrime (primeOfValuation E A))) =
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (primeOfValuation E A)) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal
        (primeOfValuation E A) (Localization.AtPrime (primeOfValuation E A))
    rw [← hloc, Ideal.map_map]
    have hgf : g.comp (algebraMap (integralClosure ℤ E).toSubring
        (Localization.AtPrime (primeOfValuation E A))) = Subring.inclusion hR :=
      IsLocalization.lift_comp hden
    rw [hgf]
    exact hq
  letI : IsLocalHom g := hgLocal
  letI : IsLocalHom e.symm.toRingHom :=
    IsLocalHom.of_surjective _ e.symm.surjective
  letI : IsLocalHom f := RingHom.isLocalHom_comp g e.symm.toRingHom
  let hsub : (LocalSubring.ofPrime (integralClosure ℤ E).toSubring
      (primeOfValuation E A)).toSubring ≤ A.toSubring := by
    intro x hx
    change x ∈ A
    have hmem : ((f ⟨x, hx⟩ : A) : E) ∈ A := (f ⟨x, hx⟩).property
    simpa only [hf, Subtype.coe_mk] using hmem
  refine ⟨hsub, ?_⟩
  have hinc : Subring.inclusion hsub = f := by
    ext x
    exact (hf x).symm
  exact hinc ▸ (inferInstance : IsLocalHom f)

private theorem primeOfValuation_ne_bot (A : ValuationSubring E)
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ) :
    primeOfValuation E A ≠ ⊥ := by
  intro hb
  have hzero : (ℓ : IsLocalRing.ResidueField A) = 0 :=
    (ringChar.spec _ ℓ).mpr (hres ▸ dvd_refl ℓ)
  have hmem : (ℓ : A) ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.residue_eq_zero_iff (ℓ : A)).mp (by simpa using hzero)
  have hq : (ℓ : 𝓞 E) ∈ primeOfValuation E A := by
    unfold primeOfValuation
    simpa using hmem
  rw [hb] at hq
  change (ℓ : 𝓞 E) = 0 at hq
  have hneq : (ℓ : E) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  exact hneq (congrArg (fun x : 𝓞 E => (x : E)) hq)

private theorem valuation_eq_ofPrime_of_ne_bot (A : ValuationSubring E)
    (hq : primeOfValuation E A ≠ ⊥) :
    A.toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring (primeOfValuation E A) := by
  let q := primeOfValuation E A
  letI : q.IsPrime := primeOfValuation_isPrime E A
  let B := (LocalSubring.ofPrime (integralClosure ℤ E).toSubring q).toSubring
  letI : IsDedekindDomain ((integralClosure ℤ E).toSubring) :=
    inferInstanceAs (IsDedekindDomain (𝓞 E))
  haveI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (integralClosure ℤ E).toSubring hq _
  haveI : IsDiscreteValuationRing B :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (LocalSubring.ofPrimeEquiv (integralClosure ℤ E).toSubring q).toRingEquiv
  letI : Algebra B E := inferInstance
  letI : IsScalarTower (integralClosure ℤ E).toSubring B E := inferInstance
  letI : IsFractionRing ((integralClosure ℤ E).toSubring) E :=
    inferInstanceAs (IsFractionRing (𝓞 E) E)
  letI : IsFractionRing B E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl B E
  let V := ((IsDiscreteValuationRing.maximalIdeal B).valuation E).valuationSubring
  have hV : V.toSubring = B := by
    change ((IsDiscreteValuationRing.maximalIdeal B).valuation E).valuationSubring.toSubring = B
    rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
    ext x
    constructor
    · rintro ⟨a, -, ha⟩
      have ha' : (a : E) = x := by simpa only [Algebra.algebraMap_ofSubsemiring_apply] using ha
      exact ha' ▸ a.property
    · intro hx
      refine ⟨⟨x, hx⟩, trivial, ?_⟩
      exact Algebra.algebraMap_ofSubsemiring_apply B ⟨x, hx⟩
  have hVL : V.toLocalSubring = LocalSubring.ofPrime (integralClosure ℤ E).toSubring q := by
    apply LocalSubring.ext
    exact hV
  have hle := ofPrime_le_valuation E A
  rw [← hVL] at hle
  exact hVL ▸ le_antisymm (V.isMax_toLocalSubring hle) hle

private theorem valuation_eq_ofPrime (A : ValuationSubring E)
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ) :
    A.toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring (primeOfValuation E A) :=
  valuation_eq_ofPrime_of_ne_bot E A (primeOfValuation_ne_bot E A ℓ hℓ hres)

private theorem valuation_isDVR (A : ValuationSubring E)
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ) :
    IsDiscreteValuationRing A := by
  let q := primeOfValuation E A
  letI : q.IsPrime := primeOfValuation_isPrime E A
  letI : IsDedekindDomain ((integralClosure ℤ E).toSubring) :=
    inferInstanceAs (IsDedekindDomain (𝓞 E))
  letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (integralClosure ℤ E).toSubring (primeOfValuation_ne_bot E A ℓ hℓ hres) _
  have hB : IsDiscreteValuationRing
      (LocalSubring.ofPrime (integralClosure ℤ E).toSubring q).toSubring :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (LocalSubring.ofPrimeEquiv (integralClosure ℤ E).toSubring q).toRingEquiv
  have he := congrArg LocalSubring.toSubring (valuation_eq_ofPrime E A ℓ hℓ hres)
  change IsDiscreteValuationRing A.toLocalSubring.toSubring
  rw [he]
  exact hB

private instance integersAction
    (F : Type*) [Field F] [Algebra F E] :
    MulSemiringAction (E ≃ₐ[F] E) ((integralClosure ℤ E).toSubring) :=
  inferInstanceAs (MulSemiringAction (E ≃ₐ[F] E) (𝓞 E))

private theorem prime_mem_iff_nonunits (A : ValuationSubring E) (x : 𝓞 E) :
    x ∈ primeOfValuation E A ↔ (x : E) ∈ A.nonunits := by
  let hR : (integralClosure ℤ E).toSubring ≤ A.toSubring := integers_le E A
  unfold primeOfValuation
  change (Subring.inclusion hR) x ∈ IsLocalRing.maximalIdeal A ↔ _
  exact (ValuationSubring.coe_mem_nonunits_iff).symm

private theorem nonunits_comap
    {K L : Type*} [Field K] [Field L]
    (A : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  simp only [ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private instance integerSubringAlgebra
    (F : Type*) [Field F] [Algebra ℚ F] [NumberField F] [Algebra F E] :
    Algebra (𝓞 F) ((integralClosure ℤ E).toSubring) :=
  inferInstanceAs (Algebra (𝓞 F) (𝓞 E))

private theorem prime_under_comap
    (F : Type*) [Field F] [Algebra ℚ F] [NumberField F]
    [Algebra F E]
    (A : ValuationSubring E) :
    (primeOfValuation E A).under (𝓞 F) =
      primeOfValuation F (A.comap (algebraMap F E)) := by
  ext x
  have hmap : ((algebraMap (𝓞 F) (𝓞 E) x : 𝓞 E) : E) =
      algebraMap F E (x : F) := by
    exact NumberField.RingOfIntegers.mapRingHom_apply (algebraMap F E) x
  change algebraMap (𝓞 F) (𝓞 E) x ∈ primeOfValuation E A ↔
    x ∈ primeOfValuation F (A.comap (algebraMap F E))
  have hl := prime_mem_iff_nonunits E A (algebraMap (𝓞 F) (𝓞 E) x)
  have hr := prime_mem_iff_nonunits F (A.comap (algebraMap F E)) x
  exact hl.trans ((hmap ▸ (nonunits_comap A (algebraMap F E) (x : F)).symm).trans hr.symm)

private theorem prime_smul (F : Type*) [Field F] [Algebra F E]
    (A : ValuationSubring E) (σ : E ≃ₐ[F] E) :
    primeOfValuation E (σ • A) = σ • primeOfValuation E A := by
  ext x
  change x ∈ primeOfValuation E (σ • A) ↔ x ∈ σ • primeOfValuation E A
  have hl := prime_mem_iff_nonunits E (σ • A) x
  have hr := prime_mem_iff_nonunits E A (σ⁻¹ • x)
  have hs : x ∈ σ • primeOfValuation E A ↔ σ⁻¹ • x ∈ primeOfValuation E A :=
    Ideal.mem_pointwise_smul_iff_inv_smul_mem
  have hm : (x : E) ∈ (σ • A).nonunits ↔ (σ⁻¹ • x : E) ∈ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [smul_inv'']
    simp
  exact hl.trans (hm.trans (hr.symm.trans hs.symm))

private theorem ofPrime_congr (R : Subring E) {q r : Ideal R}
    [q.IsPrime] [r.IsPrime] (h : q = r) :
    LocalSubring.ofPrime R q = LocalSubring.ofPrime R r := by
  subst r
  rfl

private theorem stabilizer_prime_to_decomposition
    (F : Type*) [Field F] [Algebra F E]
    (A : ValuationSubring E) (hq : primeOfValuation E A ≠ ⊥)
    (σ : E ≃ₐ[F] E)
    (hσ : σ ∈ MulAction.stabilizer (E ≃ₐ[F] E) (primeOfValuation E A)) :
    σ ∈ A.decompositionSubgroup F := by
  have hfix : σ • primeOfValuation E A = primeOfValuation E A :=
    MulAction.mem_stabilizer_iff.mp hσ
  have hq' : primeOfValuation E (σ • A) ≠ ⊥ := by
    rw [prime_smul E F A σ, hfix]
    exact hq
  have hloc := valuation_eq_ofPrime_of_ne_bot E A hq
  have hloc' := valuation_eq_ofPrime_of_ne_bot E (σ • A) hq'
  have hqeq : primeOfValuation E (σ • A) = primeOfValuation E A :=
    (prime_smul E F A σ).trans hfix
  have hloc'' : (σ • A).toLocalSubring =
      LocalSubring.ofPrime (integralClosure ℤ E).toSubring (primeOfValuation E A) :=
    hloc'.trans (ofPrime_congr E _ hqeq)
  have he : (σ • A).toSubring = A.toSubring := by
    exact (congrArg LocalSubring.toSubring (hloc''.trans hloc.symm))
  apply MulAction.mem_stabilizer_iff.mpr
  exact ValuationSubring.toSubring_injective he

private theorem inertia_to_ideal
    (F : Type*) [Field F] [Algebra F E]
    (A : ValuationSubring E) (σ : E ≃ₐ[F] E)
    (hσ : σ ∈ (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype) :
    σ ∈ (primeOfValuation E A).inertia (E ≃ₐ[F] E) := by
  obtain ⟨g, hg, rfl⟩ := hσ
  intro x
  let hR : (integralClosure ℤ E).toSubring ≤ A.toSubring := integers_le E A
  let a : A := ⟨(x : E), hR x.property⟩
  have hres : IsLocalRing.residue A (g • a) = IsLocalRing.residue A a := by
    have hh := congrArg (fun f : RingAut (IsLocalRing.ResidueField A) =>
      f (IsLocalRing.residue A a)) hg
    simpa only [MulSemiringAction.toRingAut_apply,
      IsLocalRing.ResidueField.residue_smul] using hh
  have hm : g • a - a ∈ IsLocalRing.maximalIdeal A := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    simpa [map_sub] using sub_eq_zero.mpr hres
  change (g : E ≃ₐ[F] E) • x - x ∈ primeOfValuation E A
  unfold primeOfValuation
  change (Subring.inclusion hR) ((g : E ≃ₐ[F] E) • x - x) ∈ IsLocalRing.maximalIdeal A
  have heq : (Subring.inclusion hR) ((g : E ≃ₐ[F] E) • x - x) = g • a - a := by
    apply Subtype.ext
    change ((g : E ≃ₐ[F] E) • (x : E) - x) = ((g • a : A) : E) - a
    rfl
  rw [heq]
  exact hm

private theorem decomposition_action_injective
    (F : Type*) [Field F] [Algebra F E]
    (A : ValuationSubring E) :
    Function.Injective
      (MulSemiringAction.toRingEquiv (A.decompositionSubgroup F) A) := by
  intro g h gh
  have hfix (a : A) : g • a = h • a := by
    have hh := congrArg (fun f : RingAut A => f a) gh
    simpa using hh
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  change (g : E ≃ₐ[F] E) ((a : E) / (b : E)) =
    (h : E ≃ₐ[F] E) ((a : E) / (b : E))
  rw [map_div₀, map_div₀]
  have ha : (g : E ≃ₐ[F] E) (a : E) = (h : E ≃ₐ[F] E) (a : E) :=
    congrArg (fun z : A => (z : E)) (hfix a)
  have hb : (g : E ≃ₐ[F] E) (b : E) = (h : E ≃ₐ[F] E) (b : E) :=
    congrArg (fun z : A => (z : E)) (hfix b)
  rw [ha, hb]

private theorem finite_tame_bound
    (F : Type*) [Field F] [Algebra F E]
    (A : ValuationSubring E) [IsDiscreteValuationRing A]
    (σ τ : A.decompositionSubgroup F) (hσ : σ ∈ A.inertiaSubgroup F)
    (N q : ℕ) (hσN : σ ^ N = 1) (hunit : IsUnit ((N : ℕ) : A))
    (hq : 1 ≤ q)
    (hτ : ∀ b : A, IsLocalRing.residue A (τ • b) =
      IsLocalRing.residue A b ^ q)
    (hcomm : τ * σ = σ * τ) : σ ^ (q - 1) = 1 := by
  let act : A.decompositionSubgroup F →* RingAut A :=
    MulSemiringAction.toRingAut (A.decompositionSubgroup F) A
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hm : act σ ∈ LocalCFT.inertiaAut A := by
    rw [LocalCFT.mem_inertiaAut]
    intro b
    have hh := congrArg (fun f : RingAut (IsLocalRing.ResidueField A) =>
      f (IsLocalRing.residue A b)) hσ
    simpa only [act, MulSemiringAction.toRingAut_apply,
      IsLocalRing.ResidueField.residue_smul] using hh
  have hpow : (act σ) ^ N = 1 := by rw [← map_pow, hσN, map_one]
  have hcomm' : act τ * act σ = act σ * act τ := by
    rw [← map_mul, ← map_mul, hcomm]
  have hτ' : ∀ b : A, IsLocalRing.residue A ((act τ) b) =
      IsLocalRing.residue A b ^ q := by
    intro b
    exact hτ b
  have hdvd := LocalCFT.orderOf_dvd_sub_one hπ hm hpow hunit hq hτ' hcomm'
  have hp := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [← map_pow] at hp
  exact (decomposition_action_injective E F A) (hp.trans (map_one act).symm)

private theorem p_power_isUnit
    (A : ValuationSubring E) (p ℓ k : ℕ)
    (hp : p.Prime) (hℓ : ℓ.Prime) (hneq : ℓ ≠ p)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ) :
    IsUnit ((p ^ k : ℕ) : A) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro hzero
  have hcast : (p ^ k : IsLocalRing.ResidueField A) = 0 := by
    simpa using hzero
  have hdvd : ℓ ∣ p ^ k := by
    rw [← hres]
    exact (ringChar.spec _ _).mp (by simpa only [Nat.cast_pow] using hcast)
  exact hneq (Nat.prime_eq_prime_of_dvd_pow hℓ hp hdvd)

set_option maxHeartbeats 1000000 in
private theorem finite_layer_tame_bound
    (F : Type*) [Field F] [Algebra ℚ F] [NumberField F]
    [Algebra F E] [IsGalois F E]
    (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ.Prime) (hneq : ℓ ≠ p)
    (A : ValuationSubring E)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ)
    (hbase : (primeOfValuation E A).under (𝓞 F) ≠ ⊥)
    (σ : E ≃ₐ[F] E)
    (hσ : σ ∈ (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype)
    (k : ℕ) (hσp : σ ^ (p ^ k) = 1)
    (habel : ∀ x y : E ≃ₐ[F] E, x * y = y * x) :
    σ ^ (Nat.card (𝓞 F ⧸ (primeOfValuation E A).under (𝓞 F)) - 1) = 1 := by
  let q := primeOfValuation E A
  letI : q.IsPrime := primeOfValuation_isPrime E A
  let qO : Ideal (𝓞 E) := q
  letI : qO.IsPrime := primeOfValuation_isPrime E A
  have hq : q ≠ ⊥ := primeOfValuation_ne_bot E A ℓ hℓ hres
  letI : IsDedekindDomain (𝓞 F) := inferInstance
  letI : IsDedekindDomain ((integralClosure ℤ E).toSubring) :=
    inferInstanceAs (IsDedekindDomain (𝓞 E))
  letI : (q.under (𝓞 F)).IsPrime := inferInstance
  letI : (q.under (𝓞 F)).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hbase inferInstance
  have hQ : 1 ≤ Nat.card (𝓞 F ⧸ q.under (𝓞 F)) := by
    have hlt : 1 < Nat.card (𝓞 F ⧸ q.under (𝓞 F)) :=
      Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    exact hlt.le
  letI : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq inferInstance
  letI : IsDiscreteValuationRing A := valuation_isDVR E A ℓ hℓ hres
  let τ := NT0206FrobeniusQuotient.arithFrobAtAt (F := F) qO hq
  have hτstab := NT0206FrobeniusQuotient.arithFrobAtAt_mem_stabilizer
    (F := F) qO hq
  let dτ : A.decompositionSubgroup F :=
    ⟨τ, stabilizer_prime_to_decomposition E F A hq τ hτstab⟩
  obtain ⟨dσ, hdσ, rfl⟩ := hσ
  have hdσp : dσ ^ (p ^ k) = 1 := Subtype.ext (by simpa using hσp)
  have hFrob (x : 𝓞 E) :
      Ideal.Quotient.mk q ((dτ : E ≃ₐ[F] E) • x) =
        (Ideal.Quotient.mk q x) ^ Nat.card (𝓞 F ⧸ q.under (𝓞 F)) :=
    NT0206FrobeniusQuotient.arithFrobAt_residue_pow (F := F) qO hq x
  have hτres := NT0206ResidueTransfer.numberField_frobenius_residue A q
    (valuation_eq_ofPrime E A ℓ hℓ hres) dτ
    (Nat.card (𝓞 F ⧸ q.under (𝓞 F))) hFrob
  have hcomm : dτ * dσ = dσ * dτ := Subtype.ext (habel _ _)
  have hd := finite_tame_bound E F A dσ dτ hdσ (p ^ k)
    (Nat.card (𝓞 F ⧸ q.under (𝓞 F))) hdσp
    (p_power_isUnit E A p ℓ k hp hℓ hneq hres) hQ hτres hcomm
  exact congrArg (fun z : A.decompositionSubgroup F => (z : E ≃ₐ[F] E)) hd

private theorem finite_galois_abelian
    (F L : Type*) [Field F] [Field L] [Algebra F L] [IsGalois F L]
    (p : ℕ) [Fact p.Prime]
    (γ : (L ≃ₐ[F] L) ≃* Multiplicative ℤ_[p])
    (K : FiniteGaloisIntermediateField F L)
    (x y : K ≃ₐ[F] K) : x * y = y * x := by
  obtain ⟨x', rfl⟩ :=
    (AlgEquiv.restrictNormalHom_surjective (K₁ := K) (E := L) (F := F)) x
  obtain ⟨y', rfl⟩ :=
    (AlgEquiv.restrictNormalHom_surjective (K₁ := K) (E := L) (F := F)) y
  rw [← map_mul, ← map_mul]
  congr 1
  apply γ.injective
  simp only [map_mul]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem inertia_eq_bot
    (p : ℕ) [Fact p.Prime]
    (F L : Type*) [Field F] [Algebra ℚ F] [NumberField F]
    [Field L] [Algebra F L] [IsGalois F L]
    (γ : (L ≃ₐ[F] L) ≃* Multiplicative ℤ_[p])
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hneq : ℓ ≠ p)
    (A : ValuationSubring L)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ) :
    (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype = ⊥ := by
  let B := A.comap (algebraMap F L)
  have hresB : ringChar (IsLocalRing.ResidueField B) = ℓ := by
    simpa [B] using
      (NT0206InertiaRestriction.ringChar_residue_comap A (algebraMap F L)).trans hres
  let q0 := primeOfValuation F B
  have hq0 : q0 ≠ ⊥ := primeOfValuation_ne_bot F B ℓ hℓ hresB
  letI : q0.IsPrime := primeOfValuation_isPrime F B
  letI : IsDedekindDomain (𝓞 F) := inferInstance
  letI : IsDedekindDomain ((integralClosure ℤ F).toSubring) :=
    inferInstanceAs (IsDedekindDomain (𝓞 F))
  letI : q0.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0 inferInstance
  letI : Module.Free ℤ ((integralClosure ℤ F).toSubring) :=
    inferInstanceAs (Module.Free ℤ (𝓞 F))
  letI : Module.Finite ℤ ((integralClosure ℤ F).toSubring) :=
    inferInstanceAs (Module.Finite ℤ (𝓞 F))
  letI : Finite (𝓞 F ⧸ q0) :=
    q0.finiteQuotientOfFreeOfNeBot hq0
  have hcard : Nat.card (𝓞 F ⧸ q0) - 1 ≠ 0 := by
    have hlt : 1 < Nat.card (𝓞 F ⧸ q0) :=
      Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  apply NT0206InertiaRestriction.inertia_eq_bot_of_uniform_exponent
    p F L γ A (Nat.card (𝓞 F ⧸ q0) - 1) hcard
  intro K σ hσ
  letI : NumberField K := NumberField.of_module_finite F K
  let C := A.comap (algebraMap K L)
  have hresC : ringChar (IsLocalRing.ResidueField C) = ℓ := by
    simpa [C] using
      (NT0206InertiaRestriction.ringChar_residue_comap A (algebraMap K L)).trans hres
  have hqbase : (primeOfValuation K C).under (𝓞 F) ≠ ⊥ := by
    have htower : C.comap (algebraMap F K) = B := by
      ext x
      simp only [C, B, ValuationSubring.mem_comap]
      rw [IsScalarTower.algebraMap_apply F K L]
    rw [prime_under_comap K F C, htower]
    exact hq0
  obtain ⟨k, hk⟩ :=
    NT0206InertiaRestriction.finite_layer_aut_p_power p F L γ K σ
  have hk' := finite_layer_tame_bound K F p ℓ (Fact.out : p.Prime) hℓ hneq
    C hresC hqbase σ hσ k hk (finite_galois_abelian F L p γ K)
  rwa [prime_under_comap K F C, show C.comap (algebraMap F K) = B from by
    ext x
    simp only [C, B, ValuationSubring.mem_comap]
    rw [IsScalarTower.algebraMap_apply F K L]] at hk'

end NT0206ValuationBridge


namespace Greenberg_Ex_1_14

set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine Pointwise

/-- `K/F` is a `ℤ_p`-extension, represented by its Galois structure and an
abstract group isomorphism from its Galois group to the multiplicative encoding
of `ℤ_p`. -/
structure IsZpExtension (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] : Prop where
  galois : IsGalois F K
  galZp : Nonempty ((K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p])

section Greenberg_1_14

/-- **Exercise 1.14.** Let `F_∞/F` be a `ℤ_p`-extension and `λ` a prime of `F`
with `λ ∤ p`. Then `λ` is unramified in `F_∞/F`. -/
theorem ex_1_14 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ F]
    [NumberField F] (Finf : Type) [Field Finf] [Algebra F Finf]
    (hZp : IsZpExtension p F Finf)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (A : ValuationSubring Finf)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ)
    (I : Subgroup (Finf ≃ₐ[F] Finf))
    (hI : I = (ValuationSubring.inertiaSubgroup F A).map
      (ValuationSubring.decompositionSubgroup F A).subtype) :
    I = ⊥ := by
  letI : IsGalois F Finf := hZp.galois
  obtain ⟨γ⟩ := hZp.galZp
  rw [hI]
  exact NT0206ValuationBridge.inertia_eq_bot p F Finf γ ℓ hℓ hℓp A hres

end Greenberg_1_14

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_14
