/- @problem
id:          NT-0286
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/296
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex6




namespace Sec3

namespace IV_3_ex6

variable (G : Type*) [Group G] [TopologicalSpace G]

section Machinery

variable (M : Type*) [CommGroup M] [MulDistribMulAction G M]

/-- `Z¹(G,M)`: continuous (locally constant) 1-cocycles, left convention
`f(στ) = f(σ) · σ(f(τ))`.  (Duplicate of `IV_3_ex4.Z1`.) -/
def Z1 : Subgroup (G → M) where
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

/-- `B¹(G,M)`: 1-coboundaries `f_a(σ) = σ(a)/a`, `a ∈ M`. -/
def B1 : Subgroup (G → M) where
  carrier := {f | ∃ a : M, ∀ σ : G, f σ = σ • a / a}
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

/-- `H¹(G,M) = Z¹(G,M)/B¹(G,M)`. -/
abbrev H1 : Type _ := Z1 G M ⧸ (B1 G M).subgroupOf (Z1 G M)

/-- The fixed module `M^G = {a ∈ M | σa = a for all σ ∈ G}`, as a subgroup of `M`. -/
def fixedSubgroup : Subgroup M where
  carrier := {a | ∀ σ : G, σ • a = a}
  one_mem' := fun σ => smul_one σ
  mul_mem' := by
    intro a b ha hb σ
    rw [smul_mul', ha σ, hb σ]
  inv_mem' := by
    intro a ha σ
    rw [smul_inv', ha σ]

end Machinery

/-- **Neukirch IV.§3, Exercise 6** (p. 284).
"If `1 → A → B → C → 1` is an exact sequence of continuous `G`-modules, then one has
an exact sequence
`1 → A^G → B^G → C^G → H¹(G,A) → H¹(G,B) → H¹(G,C)`."

Encoding: `ι : A →* B` and `π : B →* C` are `G`-equivariant homomorphisms forming a
short exact sequence (`hι_inj`, `hπ_surj`, `hexact`); the three modules are
continuous (`hA`, `hB`, `hC`, the open-stabilizer condition).  The six-term sequence
is produced existentially: `u₁, u₂` on fixed modules and `v₁, v₂` on `H¹` are pinned
to be the maps functorially induced by `ι` and `π` (on representatives, for the
`H¹`'s), and `δ` is pinned to be the connecting homomorphism
`c ↦ [σ ↦ σ(b)/b]` for any preimage `b` of `c` under `π` (the cocycle with values in
`A` obtained via the injection `ι`).  Exactness is: injectivity at `A^G` and
`ker = im` at the four interior nodes. -/
theorem statement [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (A B C : Type*) [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B] [MulDistribMulAction G C]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hB : ∀ b : B, IsOpen {σ : G | σ • b = b})
    (hC : ∀ c : C, IsOpen {σ : G | σ • c = c})
    (ι : A →* B) (π : B →* C)
    (hι_equiv : ∀ (σ : G) (a : A), ι (σ • a) = σ • ι a)
    (hπ_equiv : ∀ (σ : G) (b : B), π (σ • b) = σ • π b)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : ∀ b : B, π b = 1 ↔ ∃ a : A, ι a = b) :
    ∃ (u₁ : fixedSubgroup G A →* fixedSubgroup G B)
      (u₂ : fixedSubgroup G B →* fixedSubgroup G C)
      (δ : fixedSubgroup G C →* H1 G A)
      (v₁ : H1 G A →* H1 G B) (v₂ : H1 G B →* H1 G C),
      -- the five maps are the canonical ones:
      (∀ a : fixedSubgroup G A, (u₁ a : B) = ι a) ∧
      (∀ b : fixedSubgroup G B, (u₂ b : C) = π b) ∧
      (∀ (c : fixedSubgroup G C) (b : B), π b = (c : C) →
        ∀ f : Z1 G A, (∀ σ : G, ι ((f : G → A) σ) = σ • b / b) →
        δ c = QuotientGroup.mk f) ∧
      (∀ (f : Z1 G A) (g : Z1 G B),
        (∀ σ : G, (g : G → B) σ = ι ((f : G → A) σ)) →
        v₁ (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      (∀ (g : Z1 G B) (h : Z1 G C),
        (∀ σ : G, (h : G → C) σ = π ((g : G → B) σ)) →
        v₂ (QuotientGroup.mk g) = QuotientGroup.mk h) ∧
      -- exactness (`1 → A^G → B^G → C^G → H¹(G,A) → H¹(G,B) → H¹(G,C)`):
      Function.Injective u₁ ∧
      (∀ x, u₂ x = 1 ↔ ∃ y, u₁ y = x) ∧
      (∀ x, δ x = 1 ↔ ∃ y, u₂ y = x) ∧
      (∀ x, v₁ x = 1 ↔ ∃ y, δ y = x) ∧
      (∀ x, v₂ x = 1 ↔ ∃ y, v₁ y = x) := by
  sorry

end IV_3_ex6

end Sec3

end Neukirch_ANT_IV_3_Ex6
