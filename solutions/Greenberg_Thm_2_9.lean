/- @problem
id:          NT-0214
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Thm.2.9
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Thm_2_9.lean
status:      staging
targets:     thm_2_9
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/224
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Definition (profinite degree).** The profinite degree of an infinite
algebraic extension `K/F` is `lcm_{F ⊆ L ⊆ K, [L:F]<∞} [L:F]`, interpreted as a
formal product `∏_l l^{a_l}` with `0 ≤ a_l ≤ ∞`.  We model it as the supremum
over finite subextensions of the `l`-adic valuations of the degrees, i.e. the
exponent `a_l` of each prime `l`. -/
noncomputable def def_2_profinite_degree_exp {ι : Type} (degrees : ι → ℕ) (l : ℕ) :
    ℕ∞ :=
  ⨆ i, ((degrees i).factorization l : ℕ∞)

/-- "`p^∞` divides the profinite degree of `K_v/ℚ_p`": the exponent `a_p` is
infinite, i.e. the power of `p` dividing `[L:ℚ_p]` is unbounded over finite
subextensions `L`. -/
def def_2_pInfinity_divides {ι : Type} (degrees : ι → ℕ) (p : ℕ) : Prop :=
  def_2_profinite_degree_exp degrees p = ⊤

/-- Interface for the good-ordinary local Kummer data of Theorem 2.9, over an
extension `K_v/ℚ_p` with finite residue field `k_v` and `E/K_v` with good,
ordinary reduction.  `EKvQZp`, `H1E`, `H1F`, `H1T` model `E(K_v) ⊗ (ℚ_p/ℤ_p)`,
`H¹(K_v, E[p^∞])`, `H¹(K_v, 𝓕[p^∞])`, `H¹(K_v, Ẽ[p^∞])`; `kappaLoc = κ_v` is
the local Kummer map, `eps = ε_v` is induced by `𝓕[p^∞] ⊆ E[p^∞]`, and
`pi = π_v` is induced by the reduction `E[p^∞] ↠ Ẽ[p^∞]`; `degrees` lists the
degrees `[F_v^{(n)} : ℚ_p]` of the finite subextensions of `K_v/ℚ_p`.  The
fields axiomatize the standard facts used in the book's proof (the underlying
objects — local fields, `E[p^∞]`, the formal group, continuous Galois
cohomology — are absent from Mathlib v4.29.1):

* `exact_eps_pi` — `im(ε_v) = ker(π_v)`: exactness of the long cohomology
  sequence of `0 → 𝓕[p^∞] → E[p^∞] → Ẽ[p^∞] → 0`;
* `pi_kappa` — `π_v ∘ κ_v = 0`: the reduction of a Kummer cocycle
  `g ↦ g(Q) - Q` is a coboundary for `Ẽ[p^∞]` (argument from the proof of
  Theorem 2.6, quoted in the proof of Theorem 2.9);
* `index_bound` — a uniform bound `p^m` (with `p^m = |Ẽ(k_v)_p|`, finite since
  the residue field `k_v` is finite) on the exponent of `im(ε_v)/im(κ_v)`:
  by Theorem 2.8 the finite-level quotients `im(ε_v^{(n)})/im(κ_v^{(n)})` are
  cyclic of order dividing `|Ẽ(k_v)_p|`, and `im(ε_v)/im(κ_v)` is their direct
  limit;
* `h1F_pdivisible` — if `p^∞` divides the profinite degree of `K_v/ℚ_p`, then
  `H¹(K_v, 𝓕[p^∞])` is `p`-divisible: `G_{K_v}` then has `p`-cohomological
  dimension `1`, because the `p`-primary Brauer group of `K_v` vanishes (local
  class field theory: a Brauer class of order `p^m` dies in any extension of
  degree divisible by `p^m`).

The conclusion `im(κ_v) = im(ε_v)` of Theorem 2.9 is derivable from these
fields — `⊆` from `pi_kappa` and `exact_eps_pi`; `⊇` by dividing an element of
`im(ε_v)` by `p^m` inside `H¹(K_v, 𝓕[p^∞])` (using `h1F_pdivisible`, hence the
hypothesis on the profinite degree) and applying `index_bound` — but is not
itself a field. -/
structure FiniteResidueOrdinaryData (p : ℕ) [Fact p.Prime]
    {EKvQZp H1E H1F H1T : Type} [AddCommGroup EKvQZp] [AddCommGroup H1E]
    [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    {ι : Type} (degrees : ι → ℕ) : Prop where
  exact_eps_pi : ∀ y : H1E, y ∈ eps.range ↔ pi y = 0
  pi_kappa : ∀ x : EKvQZp, pi (kappaLoc x) = 0
  index_bound : ∃ m : ℕ, ∀ z : H1F, p ^ m • eps z ∈ kappaLoc.range
  h1F_pdivisible : def_2_pInfinity_divides degrees p →
    ∀ y : H1F, ∃ z : H1F, p • z = y

section Greenberg_2_9

/-- **Theorem 2.9.** Assume `K_v` is an extension of `ℚ_p` with finite residue
field `k_v`, and that the profinite degree of `K_v/ℚ_p` is divisible by `p^∞`.
Then `im(κ_v) = im(ε_v)`.  (In particular this holds when `K_v` is a ramified
`ℤ_p`-extension of a finite extension `F_v` of `ℚ_p`.)

Conditional formalization.  The good-ordinary local setup — the reduction
sequence, the vanishing of `π_v ∘ κ_v`, the finite-residue-field bound coming
from Theorem 2.8, and the conditional `p`-divisibility of `H¹(K_v, 𝓕[p^∞])` —
is supplied by the interface `FiniteResidueOrdinaryData` (see its docstring for
the standard facts each field encodes); `def_2_pInfinity_divides` is a genuine
definition of the divisibility hypothesis, which enters the proof through the
field `h1F_pdivisible`. -/
theorem thm_2_9 {p : ℕ} [Fact p.Prime] {EKvQZp H1E H1F H1T : Type}
    [AddCommGroup EKvQZp] [AddCommGroup H1E] [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    {ι : Type} (degrees : ι → ℕ)  -- degrees of finite subextensions of K_v/ℚ_p
    (hdata : FiniteResidueOrdinaryData p kappaLoc eps pi degrees)
    (hpinf : def_2_pInfinity_divides degrees p) :
    (kappaLoc.range : AddSubgroup H1E) = eps.range := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    apply (hdata.exact_eps_pi (kappaLoc x)).2
    exact hdata.pi_kappa x
  · obtain ⟨m, hbound⟩ := hdata.index_bound
    have hdivpow : ∀ n : ℕ, ∀ y : H1F, ∃ z : H1F, p ^ n • z = y := by
      intro n
      induction n with
      | zero =>
          intro y
          exact ⟨y, by simp⟩
      | succ n ih =>
          intro y
          obtain ⟨y', hy'⟩ := hdata.h1F_pdivisible hpinf y
          obtain ⟨z, hz⟩ := ih y'
          refine ⟨z, ?_⟩
          rw [pow_succ', ← smul_smul, hz, hy']
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨z', hz'⟩ := hdivpow m z
    have hzmem : p ^ m • eps z' ∈ kappaLoc.range := hbound z'
    have hmap : eps (p ^ m • z') = p ^ m • eps z' := map_nsmul eps (p ^ m) z'
    rw [← hmap, hz'] at hzmem
    exact hzmem

end Greenberg_2_9

end Greenberg.IwasawaBenchmark
