/- @problem
id:          NT-0285
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/295
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex5




namespace Sec3

namespace IV_3_ex5

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `Z¹(G,A)`: continuous (locally constant) 1-cocycles, left convention
`f(στ) = f(σ) · σ(f(τ))`.  (Duplicate of `IV_3_ex4.Z1`; the namespace is
self-contained.) -/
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

/-- A function `f : G → A` "is inflated from level `N`" if it is constant on the
(left) cosets of `N` and takes values in the fixed module `A^N`.  A cocycle with
this property is exactly the inflation of a (unique) cocycle in `Z¹(G/N, A^N)`, and
conversely. -/
def IsInflatedFrom (N : Subgroup G) (f : G → A) : Prop :=
  (∀ σ x : G, x ∈ N → f (σ * x) = f σ) ∧
  ∀ σ x : G, x ∈ N → x • f σ = f σ

/-- **Neukirch IV.§3, Exercise 5** (p. 284).
"Show that `H¹(G,A) = varinjlim H¹(G/N, A^N)`, where `N` varies over all the open
normal subgroups of `G`."  (Notation as in Exercise 4.)

Encoding: the direct limit statement is unfolded into its two concrete component
assertions about the canonical (inflation) maps `H¹(G/N, A^N) → H¹(G,A)`, stated at
the level of cocycles inflated from level `N` (see `IsInflatedFrom`; such cocycles
represent classes of `H¹(G/N, A^N)`, and the transition maps of the direct system
leave the inflated function unchanged):
1. *(the colimit map is surjective)* every class in `H¹(G,A)` is, modulo `B¹(G,A)`,
   the inflation of a cocycle from some open normal level `N`;
2. *(the colimit map is injective)* if a cocycle inflated from level `N` becomes a
   coboundary in `H¹(G,A)`, then it is already a coboundary at some deeper open
   normal level `N' ⊆ N`, i.e. the coboundary of an element of `A^{N'}` — so its
   class dies in the direct system.
Together these say exactly that the canonical map
`varinjlim H¹(G/N, A^N) → H¹(G,A)` is bijective. -/
theorem statement [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a}) :
    -- (1) surjectivity: every continuous cocycle is cohomologous to one inflated
    -- from an open normal level
    (∀ F : Z1 G A, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∃ f : Z1 G A, IsInflatedFrom G A N (f : G → A) ∧
        ∃ a : A, ∀ σ : G, (F : G → A) σ = (f : G → A) σ * (σ • a / a)) ∧
    -- (2) injectivity: an inflated cocycle that is a coboundary over `G` is a
    -- coboundary of a fixed element at some deeper open normal level
    (∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) →
      ∀ f : Z1 G A, IsInflatedFrom G A N (f : G → A) →
        (∃ a : A, ∀ σ : G, (f : G → A) σ = σ • a / a) →
        ∃ N' : Subgroup G, N'.Normal ∧ IsOpen (N' : Set G) ∧ N' ≤ N ∧
          ∃ a : A, (∀ x : G, x ∈ N' → x • a = a) ∧
            ∀ σ : G, (f : G → A) σ = σ • a / a) := by
  sorry

end IV_3_ex5

end Sec3

end Neukirch_ANT_IV_3_Ex5
