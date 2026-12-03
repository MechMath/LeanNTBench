/- @problem
id:          NT-0277
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex1.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/287
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_2_Ex1




namespace Sec2

open Filter Topology

/- ═══════════════ Preliminary: Ẑ = lim ℤ/nℤ (book p. 273–274) ═══════════════ -/

namespace IV_2_ZHat

/-- The projective limit `lim ℤ/nℤ` (over `n ∈ ℕ+`, ordered by divisibility), realized
concretely as the subring of `Π n : ℕ+, ZMod n` consisting of the families that are
compatible under the canonical projections `ℤ/nℤ → ℤ/dℤ` for `d ∣ n`. -/
def compatibleSubring : Subring (Π n : ℕ+, ZMod n) where
  carrier := {f | ∀ (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod d) (f n) = f d}
  zero_mem' := by intro d n h; simp
  one_mem' := by intro d n h; simp only [Pi.one_apply, map_one]
  add_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.add_apply, map_add, ha d n h, hb d n h]
  neg_mem' := fun {a} ha => by
    intro d n h
    simp only [Pi.neg_apply, map_neg, ha d n h]
  mul_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.mul_apply, map_mul, ha d n h, hb d n h]

/-- `Ẑ = lim ℤ/nℤ`, the profinite completion of `ℤ` (Neukirch IV.§2, Example 9).
As a type it carries the commutative ring structure of the subring `compatibleSubring`
and the subspace topology of the product topology (each `ZMod n` discrete); the canonical
map `ℤ → Ẑ` is the integer cast (diagonal embedding `n ↦ (n mod m)ₘ`). -/
abbrev ZHat : Type := compatibleSubring

end IV_2_ZHat

namespace IV_2_ex1

open IV_2_ZHat

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 1** (extension part). "Show that, for a profinite group `G`,
the power map `G × ℤ → G`, `(σ, n) ↦ σⁿ`, extends to a continuous map
`G × Ẑ → G`, `(σ, a) ↦ σᵃ`."

The extension is moreover unique (`ℤ` is dense in `Ẑ` and `G` is Hausdorff), which is what
makes the notation `σᵃ` well defined; we state existence and uniqueness together. -/
theorem statement_a :
    ∃! f : G × ZHat → G,
      Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n := by
  sorry

/-- **Neukirch IV.§2, Exercise 1** (first power rule). "… and that one has
`(σᵃ)ᵇ = σᵃᵇ` …" — stated for any continuous extension `f` of the power map
(by `statement_a` there is exactly one). -/
theorem statement_b (f : G × ZHat → G) (hf : Continuous f)
    (hext : ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n)
    (σ : G) (a b : ZHat) :
    f (f (σ, a), b) = f (σ, a * b) := by
  sorry

/-- **Neukirch IV.§2, Exercise 1** (second power rule). "… and `σᵃ⁺ᵇ = σᵃ σᵇ` if `G` is
abelian." — stated for any continuous extension `f` of the power map. -/
theorem statement_c (hab : ∀ x y : G, x * y = y * x)
    (f : G × ZHat → G) (hf : Continuous f)
    (hext : ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n)
    (σ : G) (a b : ZHat) :
    f (σ, a + b) = f (σ, a) * f (σ, b) := by
  sorry

/-- **Neukirch IV.§2, Exercise 1** (all parts). "Show that, for a profinite group `G`, the
power map `G × ℤ → G`, `(σ, n) ↦ σⁿ`, extends to a continuous map `G × Ẑ → G`,
`(σ, a) ↦ σᵃ`, and that one has `(σᵃ)ᵇ = σᵃᵇ` and `σᵃ⁺ᵇ = σᵃ σᵇ` if `G` is abelian." -/
theorem statement :
    ∃ f : G × ZHat → G,
      (Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n) ∧
      (∀ g : G × ZHat → G,
        (Continuous g ∧ ∀ (σ : G) (n : ℤ), g (σ, (n : ZHat)) = σ ^ n) → g = f) ∧
      (∀ (σ : G) (a b : ZHat), f (f (σ, a), b) = f (σ, a * b)) ∧
      ((∀ x y : G, x * y = y * x) →
        ∀ (σ : G) (a b : ZHat), f (σ, a + b) = f (σ, a) * f (σ, b)) := by
  sorry

end IV_2_ex1

end Sec2

end Neukirch_ANT_IV_2_Ex1
