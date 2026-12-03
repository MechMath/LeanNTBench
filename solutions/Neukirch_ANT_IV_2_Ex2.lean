/- @problem
id:          NT-0278
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex2.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/288
upstream:
reviewed_by:
defects:
-/
import Mathlib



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

namespace IV_2_ex2

open IV_2_ZHat

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 2.** "If `σ ∈ G` and `a = lim_{i→∞} aᵢ ∈ Ẑ` with `aᵢ ∈ ℤ`,
then `σᵃ = lim_{i→∞} σ^{aᵢ}` is in `G`."

Here `σᵃ = f (σ, a)` for the (unique, by Exercise 1) continuous extension `f` of the power
map, which we carry as a hypothesis; the limits are ordinary topological limits of
sequences (`Filter.Tendsto` along `atTop`), and the conclusion asserts in particular that
the limit of the `σ^{aᵢ}` exists in `G`. -/
theorem statement (f : G × ZHat → G) (hf : Continuous f)
    (hext : ∀ (σ : G) (n : ℤ), f (σ, (n : ZHat)) = σ ^ n)
    (σ : G) (a : ZHat) (aseq : ℕ → ℤ)
    (ha : Tendsto (fun i => ((aseq i : ℤ) : ZHat)) atTop (𝓝 a)) :
    Tendsto (fun i => σ ^ aseq i) atTop (𝓝 (f (σ, a))) := by
  have hpair : Tendsto (fun i => (σ, ((aseq i : ℤ) : ZHat))) atTop (𝓝 (σ, a)) :=
    tendsto_const_nhds.prodMk_nhds ha
  have h := (hf.tendsto (σ, a)).comp hpair
  simpa only [Function.comp_def, hext] using h

end IV_2_ex2

end Sec2
