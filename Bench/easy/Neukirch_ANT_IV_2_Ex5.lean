/- @problem
id:          NT-0281
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex5.lean
status:      in-review
targets:     statement_a, statement_b, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/291
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_2_Ex5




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

namespace IV_2_ex4

/-- `K` is a `p`-Sylow subgroup of the (finite) group `Q`: a `p`-subgroup that is maximal
among `p`-subgroups. (For finite `Q` this is the classical notion; it matches the fields of
Mathlib's `Sylow p Q`. It is applied below only to the finite quotients `G/N`.) -/
def IsSylowOf (p : ℕ) {Q : Type*} [Group Q] (K : Subgroup Q) : Prop :=
  IsPGroup p K ∧ ∀ L : Subgroup Q, IsPGroup p L → K ≤ L → K = L

end IV_2_ex4

namespace IV_2_ex5

open IV_2_ZHat

/-- Additive analogue of `IsPGroup`: every element is killed by a power of `p`. -/
def IsAddPGroup (p : ℕ) (Q : Type*) [AddGroup Q] : Prop :=
  ∀ a : Q, ∃ k : ℕ, (p ^ k) • a = 0

/-- Additive analogue of `IV_2_ex4.IsSylowOf`: an additive `p`-subgroup maximal among
additive `p`-subgroups (applied below only to the finite quotients). -/
def IsAddSylowOf (p : ℕ) {Q : Type*} [AddGroup Q] (K : AddSubgroup Q) : Prop :=
  IsAddPGroup p K ∧ ∀ L : AddSubgroup Q, IsAddPGroup p L → K ≤ L → K = L

/-- The Exercise-4 notion of `p`-Sylow subgroup, for the (additively written) abelian
profinite group `Ẑ`: a closed additive subgroup `H` such that for every open (automatically
normal) subgroup `N`, the image `(H + N)/N` of `H` in `Ẑ/N` is a `p`-Sylow subgroup. -/
def IsPSylowAddSubgroup (p : ℕ) (H : AddSubgroup ZHat) : Prop :=
  IsClosed (H : Set ZHat) ∧
    ∀ N : AddSubgroup ZHat,
      IsOpen (N : Set ZHat) → IsAddSylowOf p (H.map (QuotientAddGroup.mk' N))

/-- The `p`-part of `Ẑ`: the additive subgroup of all `a ∈ Ẑ ⊆ Π_n ℤ/nℤ` whose components
at all `n` prime to `p` vanish. (Under `Ẑ ≅ Π_q ℤ_q` this is exactly the factor `ℤ_p`.) -/
def pPart (p : ℕ) : AddSubgroup ZHat where
  carrier := {a | ∀ n : ℕ+, p.Coprime n → a.1 n = 0}
  zero_mem' := by intro n hn; rfl
  add_mem' := fun {a b} ha hb => by
    intro n hn
    show a.1 n + b.1 n = 0
    rw [ha n hn, hb n hn, add_zero]
  neg_mem' := fun {a} ha => by
    intro n hn
    show -(a.1 n) = 0
    rw [ha n hn, neg_zero]

/-- **Neukirch IV.§2, Exercise 5** (first group). "What is the `p`-Sylow subgroup of `Ẑ`?"

Answer: the `p`-part `pPart p` (the elements whose components away from `p` vanish); it is
the unique `p`-Sylow subgroup of `Ẑ` (in the sense of Exercise 4, additively written), and
it is topologically isomorphic to the additive group of `ℤ_p`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] :
    IsPSylowAddSubgroup p (pPart p) ∧
    (∀ H : AddSubgroup ZHat, IsPSylowAddSubgroup p H → H = pPart p) ∧
    Nonempty (pPart p ≃ₜ+ ℤ_[p]) := by
  sorry

/-- Multiplicative `p`-Sylow-subgroup predicate (Exercise 4) for the profinite group
`ℤ_p^* = ℤ_[p]ˣ` (abelian, so all subgroups are normal). -/
def IsPSylowSubgroupOfUnits (p : ℕ) [Fact p.Prime] (H : Subgroup ℤ_[p]ˣ) : Prop :=
  IsClosed (H : Set ℤ_[p]ˣ) ∧
    ∀ N : Subgroup ℤ_[p]ˣ,
      IsOpen (N : Set ℤ_[p]ˣ) → IV_2_ex4.IsSylowOf p (H.map (QuotientGroup.mk' N))

/-- The group of principal units `1 + pℤ_p ⊆ ℤ_p^*`: the kernel of the reduction map
`ℤ_[p]ˣ → (ℤ/pℤ)ˣ`. (For `p = 2` this is all of `ℤ_2^*`.) -/
noncomputable def principalUnits (p : ℕ) [Fact p.Prime] : Subgroup ℤ_[p]ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).ker

/-- **Neukirch IV.§2, Exercise 5** (second group). "What is the `p`-Sylow subgroup of
`ℤ_p^*`?"

Answer: the group of principal units `1 + pℤ_p` (the kernel of reduction mod `p`); it is
the unique `p`-Sylow subgroup of `ℤ_p^*`. (For `p = 2` the kernel is all of `ℤ_2^*`, which
is indeed its own `2`-Sylow subgroup, `ℤ_2^*` being a pro-`2`-group.) -/
theorem statement_b (p : ℕ) [Fact p.Prime] :
    IsPSylowSubgroupOfUnits p (principalUnits p) ∧
    (∀ H : Subgroup ℤ_[p]ˣ, IsPSylowSubgroupOfUnits p H → H = principalUnits p) := by
  sorry

/-- **Neukirch IV.§2, Exercise 5** (both groups). "What is the `p`-Sylow subgroup of `Ẑ`
and of `ℤ_p^*`?" — combined answer: the `p`-part of `Ẑ` (a copy of `ℤ_p`), resp. the
principal units `1 + pℤ_p`. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    (IsPSylowAddSubgroup p (pPart p) ∧
      (∀ H : AddSubgroup ZHat, IsPSylowAddSubgroup p H → H = pPart p) ∧
      Nonempty (pPart p ≃ₜ+ ℤ_[p])) ∧
    (IsPSylowSubgroupOfUnits p (principalUnits p) ∧
      (∀ H : Subgroup ℤ_[p]ˣ, IsPSylowSubgroupOfUnits p H → H = principalUnits p)) := by
  sorry

end IV_2_ex5

end Sec2

end Neukirch_ANT_IV_2_Ex5
