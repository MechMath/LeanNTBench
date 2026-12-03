/- @problem
id:          NT-0341
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_I_12_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/350
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_12_12


/- ═══════════════ I.(12.12) Theorem — orders: 𝒪_K*/𝒪* & Pic(𝒪) finite, class-number/index formula, rank 𝒪* = r+s−1 ═══════════════ -/

namespace I_12_12

open scoped NumberField
open NumberField NumberField.InfinitePlace

/-! ## Setup: an order `𝒪` in a number field `K`.

We model an order `𝒪` in `K` as a subring of `K` that is contained in the ring of
integers `𝓞 K` (its elements are integral over `ℤ`) and is a free `ℤ`-module of rank
`[K : ℚ]`. Under these hypotheses the normalization of `𝒪` is exactly `𝓞 K` (the maximal
order), as in Neukirch §12. -/

/-- The canonical ring embedding of an order `𝒪 ⊆ K` (every element integral over `ℤ`)
into the maximal order `𝓞 K`. -/
def toOK {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) : 𝒪 →+* 𝓞 K where
  toFun x := ⟨(x : K), hInt x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The unit-index quotient `𝒪_K* / 𝒪*`: the cokernel of `𝒪ˣ → (𝓞 K)ˣ`. -/
def unitsQuot {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) : Type _ :=
  (𝓞 K)ˣ ⧸ (Units.map (toOK 𝒪 hInt : 𝒪 →* 𝓞 K)).range

/-- The rank of a (finitely generated) commutative group `G`, i.e. the free rank of the
finitely generated abelian group `Additive G`, computed as the `ℚ`-dimension of
`ℚ ⊗[ℤ] Additive G` (tensoring with `ℚ` kills torsion and leaves the free rank). -/
noncomputable def grpRank (G : Type*) [CommGroup G] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive G))

/-- The conductor `𝔣` of the order, as an ideal of `𝓞 K`: the largest ideal of `𝓞 K`
contained in (the image of) `𝒪`, i.e. `𝔣 = {a ∈ 𝓞 K : a · 𝓞 K ⊆ 𝒪}`. -/
def IsConductor {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) (f : Ideal (𝓞 K)) : Prop :=
  ∀ a : 𝓞 K, a ∈ f ↔ ∀ b : 𝓞 K, ∃ c : 𝒪, toOK 𝒪 hInt c = a * b

/-- The contraction of the conductor to the order `𝒪` (an ideal of `𝒪`), so that the
quotient ring `𝒪 / 𝔣` makes sense. -/
def IsConductorContraction {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) (f : Ideal (𝓞 K)) (f𝒪 : Ideal 𝒪) : Prop :=
  ∀ x : 𝒪, x ∈ f𝒪 ↔ toOK 𝒪 hInt x ∈ f

/-- (12.12) Theorem (Dirichlet unit theorem and finiteness of the class group for orders).

Let `𝒪` be an order in an algebraic number field `K`, `𝓞 K` the maximal order, `𝔣` the
conductor of `𝒪` (`f`, an ideal of `𝓞 K`), and `f𝒪` its contraction to `𝒪`.

Then:
* the unit-index quotient `𝒪_K* / 𝒪*` and the Picard group `Pic(𝒪) = ClassGroup 𝒪` are finite;
* the class-number formula holds (stated in cross-multiplied form to avoid `ℕ`-division):
  `#Pic(𝒪) · (𝒪_K* : 𝒪*) · #(𝒪/𝔣)*  =  h_K · #(𝒪_K/𝔣)*`;
* `rank(𝒪*) = rank(𝒪_K*) = r + s − 1`, where `r = #real places`, `s = #complex places`. -/
theorem statement {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    -- order hypotheses: `𝒪 ⊆ 𝓞 K` and `𝒪` is a free `ℤ`-module of rank `[K : ℚ]`.
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ 𝒪))
    -- the conductor and its contraction:
    (f : Ideal (𝓞 K)) (hf : IsConductor 𝒪 hInt f)
    (f𝒪 : Ideal 𝒪) (hf𝒪 : IsConductorContraction 𝒪 hInt f f𝒪) :
    -- (1) finiteness of `𝒪_K*/𝒪*` and `Pic(𝒪)`
    (Finite (unitsQuot 𝒪 hInt) ∧ Finite (ClassGroup 𝒪)) ∧
    -- (2) class-number formula (cross-multiplied):
    --   #Pic(𝒪) · (𝒪_K* : 𝒪*) · #(𝒪/𝔣)* = h_K · #(𝒪_K/𝔣)*
    (Nat.card (ClassGroup 𝒪) * Nat.card (unitsQuot 𝒪 hInt) * Nat.card ((𝒪 ⧸ f𝒪)ˣ)
        = NumberField.classNumber K * Nat.card ((𝓞 K ⧸ f)ˣ)) ∧
    -- (3) Dirichlet rank: rank(𝒪*) = rank(𝒪_K*) = r + s − 1
    (grpRank 𝒪ˣ = grpRank (𝓞 K)ˣ ∧
      grpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1) := by
  sorry

end I_12_12

end Neukirch_ANT_I_12_12
