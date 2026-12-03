/- @problem
id:          NT-0221
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Thm.2.6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Thm_2_6.lean
status:      in-review
targets:     thm_2_6
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/231
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Thm_2_6


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- The maximal divisible subgroup `A_div` of an abelian group `A`.

A REAL definition: the join (`sSup`) of all *divisible* subgroups `B ≤ A`, where
`B` is divisible iff every `b ∈ B` is divisible (inside `B`) by every positive
integer `n` (i.e. `∀ n > 0, ∀ b ∈ B, ∃ b' ∈ B, n • b' = b`).  The supremum of a
family of divisible subgroups is again divisible, so this is genuinely the unique
maximal divisible subgroup of `A`.  Used wherever the chapter writes `(·)_div`,
e.g. in Theorem 2.6's `im(ε_v)_div`. -/
def divSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  sSup {B : AddSubgroup A | ∀ (n : ℕ), 0 < n → ∀ b ∈ B, ∃ b' ∈ B, n • b' = b}

/-- The maximal divisible subgroup `B_div` of an `AddSubgroup B ≤ A`, viewed back
as an `AddSubgroup` of `A`.  This is the faithful meaning of `im(ε_v)_div` in
Theorem 2.6 / Exercise 2.14: the maximal divisible subgroup *of `im(ε_v)`
itself*, not the intersection of `im(ε_v)` with the maximal divisible subgroup of
the ambient group. -/
noncomputable def divSubgroupOf {A : Type} [AddCommGroup A] (B : AddSubgroup A) :
    AddSubgroup A :=
  (divSubgroup B).map B.subtype

/-- Interface for the good-ordinary local Kummer data of Theorem 2.6, over a
finite extension `K_v/ℚ_p` of degree `d` with `E/K_v` of good, ordinary
reduction.  `EKvQZp`, `H1E`, `H1F`, `H1T` model `E(K_v) ⊗ (ℚ_p/ℤ_p)`,
`H¹(K_v, E[p^∞])`, `H¹(K_v, 𝓕[p^∞])`, `H¹(K_v, Ẽ[p^∞])`; `kappaLoc = κ_v` is
the local Kummer map, `eps = ε_v` is induced by `𝓕[p^∞] ⊆ E[p^∞]`, and
`pi = π_v` is induced by the reduction `E[p^∞] ↠ Ẽ[p^∞]`.  The fields
axiomatize the standard facts used in the book's proof (the underlying objects —
local fields, `E[p^∞]`, the formal group, continuous Galois cohomology — are
absent from Mathlib v4.29.1):

* `exact_eps_pi` — `im(ε_v) = ker(π_v)`: exactness of the long cohomology
  sequence of `0 → 𝓕[p^∞] → E[p^∞] → Ẽ[p^∞] → 0`;
* `pi_kappa` — `π_v ∘ κ_v = 0`: the reduction of a Kummer cocycle
  `g ↦ g(Q) - Q` is a coboundary for `Ẽ[p^∞]` (the first step of the book's
  proof of Theorem 2.6);
* `eps_div_structure` — `im(ε_v)_div ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`: `im(ε_v)` is
  cofinitely generated of `ℤ_p`-corank `[K_v:ℚ_p]`, because `ker(ε_v)` is
  finite (bounded by `H⁰(K_v, Ẽ[p^∞]) = Ẽ(k_v)_p`) and the Corank Lemma
  (Tate's theorems) applied to `A = 𝓕[p^∞]` — where `r = 1`,
  `H⁰(K_v, 𝓕[p^∞])` is finite, and `H⁰(K_v, Â(1)) = 0` since the twist is by
  the nontrivial character `ψ` — gives
  `corank H¹(K_v, 𝓕[p^∞]) = [K_v:ℚ_p]`; the divisible part of a cofinitely
  generated module of corank `d` is `(ℚ_p/ℤ_p)^d`.

The conclusion `im(κ_v) = im(ε_v)_div` of Theorem 2.6 is derivable from these
fields together with the hypothesis `hkappa_iso` — `im(κ_v) ⊆ im(ε_v)` from
`pi_kappa` and `exact_eps_pi`; `im(κ_v)` is divisible (being `≅ (ℚ_p/ℤ_p)^d`),
hence contained in the maximal divisible subgroup `im(ε_v)_div`; and a divisible
subgroup `≅ (ℚ_p/ℤ_p)^d` of a group `≅ (ℚ_p/ℤ_p)^d` is the whole group (compare
`p^n`-torsion and induct using divisibility) — but is not itself a field. -/
structure GoodOrdinaryLocalData (p : ℕ) [Fact p.Prime]
    {EKvQZp H1E H1F H1T : Type} [AddCommGroup EKvQZp] [AddCommGroup H1E]
    [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    (d : ℕ) : Prop where
  exact_eps_pi : ∀ y : H1E, y ∈ eps.range ↔ pi y = 0
  pi_kappa : ∀ x : EKvQZp, pi (kappaLoc x) = 0
  eps_div_structure : Nonempty (↥(divSubgroupOf eps.range) ≃+ (Fin d → QpZp p))

section Greenberg_2_6

/-- **Theorem 2.6.** Assume `K_v` is a finite extension of `ℚ_p` and `E` has
good, ordinary reduction at `v`.  Then `im(κ_v) = im(ε_v)_div`, where
`ε_v : H¹(K_v, 𝓕[p^∞]) → H¹(K_v, E[p^∞])` is induced by `𝓕[p^∞] ⊆ E[p^∞]`.

Conditional formalization.  `im(ε_v)_div` is the genuine maximal divisible
subgroup (`divSubgroupOf`); the good-ordinary local setup — the reduction
sequence, the vanishing of `π_v ∘ κ_v`, and the corank computation
`im(ε_v)_div ≅ (ℚ_p/ℤ_p)^d` from the Corank Lemma — is supplied by the
interface `GoodOrdinaryLocalData` (see its docstring for the standard facts
each field encodes).  The hypothesis `hkappa_iso` records Lutz's theorem (2.5):
`im(κ_v) ≅ E(K_v) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`. -/
theorem thm_2_6 {p : ℕ} [Fact p.Prime] {EKvQZp H1E H1F H1T : Type}
    [AddCommGroup EKvQZp] [AddCommGroup H1E] [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    (d : ℕ) (hd : 0 < d)  -- `d = [K_v : ℚ_p]`, a finite extension of ℚ_p
    -- the good-ordinary local data (reduction sequence, `π_v ∘ κ_v = 0`, corank of `im ε_v`):
    (hdata : GoodOrdinaryLocalData p kappaLoc eps pi d)
    -- Lutz's theorem (2.5): `im(κ_v) ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`:
    (hkappa_iso : Nonempty (kappaLoc.range ≃+ (Fin d → QpZp p))) :
    -- `im(κ_v) = im(ε_v)_div`:
    (kappaLoc.range : AddSubgroup H1E) = divSubgroupOf eps.range := by
  sorry

end Greenberg_2_6

end Greenberg.IwasawaBenchmark

end Greenberg_Thm_2_6
