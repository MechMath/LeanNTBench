/- @problem
id:          NT-0219
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_2_9.lean
status:      staging
targets:     ex_2_9
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/229
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Definition (`p`-primary Selmer group, eq. (2.3)).**
`Sel_E(K)_p = ker( H¹(K, E[p^∞]) → ∏_v H¹(K_v, E[p^∞]) / im(κ_v) )`, `v` over all
primes of `K`.  Encoded as `{[φ] : res_v([φ]) ∈ im(κ_v) for all v}`. -/
def def_2_Sel_p_primary {ι : Type} {H1E : Type} {H1Eloc : ι → Type}
    {EKvQZp : ι → Type} [AddCommGroup H1E] [∀ v, AddCommGroup (H1Eloc v)]
    [∀ v, AddCommGroup (EKvQZp v)]
    (res : ∀ v, H1E →+ H1Eloc v) (kappaLoc : ∀ v, EKvQZp v →+ H1Eloc v) :
    AddSubgroup H1E :=
  { carrier := {x | ∀ v, res v x ∈ (kappaLoc v).range}
    zero_mem' := by intro v; simp
    add_mem' := by
      intro a c ha hc v
      simpa [map_add] using AddSubgroup.add_mem _ (ha v) (hc v)
    neg_mem' := by
      intro a ha v
      simpa [map_neg] using AddSubgroup.neg_mem _ (ha v) }

/-- **Exercise 2.9 setup (Selmer group via `F_Σ`).** Let `E/F` over a number
field, `Σ` a finite set of primes of `F` containing the archimedean primes,
those over `p`, and the bad primes; `F_Σ` the maximal extension of `F`
unramified outside `Σ`; `F ⊆ K ⊆ F_Σ`; `Σ_K` the primes of `K` over `Σ`.
This is the `Σ`-restricted Selmer condition inside `H¹(F_Σ/K, E[p^∞])`:
`ker( H¹(F_Σ/K, E[p^∞]) → ∏_{η∈Σ_K} H¹(K_η, E[p^∞])/im(κ_η) )`, encoded as
the subgroup of classes whose restrictions at all `v ∈ Σ` lie in `im(κ_v)`. -/
def selmerSigma {ι : Type} {H1Sigma : Type} {H1Eloc : ι → Type} {EKvQZp : ι → Type}
    [AddCommGroup H1Sigma] [∀ v, AddCommGroup (H1Eloc v)] [∀ v, AddCommGroup (EKvQZp v)]
    (Sigma : Set ι) (resSigma : ∀ v, H1Sigma →+ H1Eloc v)
    (kappaLoc : ∀ v, EKvQZp v →+ H1Eloc v) : AddSubgroup H1Sigma where
  carrier := {x | ∀ v ∈ Sigma, resSigma v x ∈ (kappaLoc v).range}
  zero_mem' := by intro v _; simp
  add_mem' := by
    intro a c ha hc v hv
    simpa [map_add] using AddSubgroup.add_mem _ (ha v hv) (hc v hv)
  neg_mem' := by
    intro a ha v hv
    simpa [map_neg] using AddSubgroup.neg_mem _ (ha v hv)

section Greenberg_2_9_ex

/-- **Exercise 2.9.** `Sel_E(K)_p = ker(H¹(F_Σ/K, E[p^∞]) → ∏_{η∈Σ_K}
H¹(K_η, E[p^∞])/im(κ_η))`: the `Σ`-restricted (inflation) description of the
`p`-primary Selmer group equals the full one `def_2_Sel_p_primary`.

Conditional formalization.  The Galois-cohomological input that the book takes
for granted is supplied as interface hypotheses on abstract carriers
(`H1Sigma = H¹(F_Σ/K, E[p^∞])`, `H1E = H¹(K, E[p^∞])`,
`H1FSigma = H¹(F_Σ, E[p^∞])`):

* `hinfl_inj` — the inflation `infl : H¹(F_Σ/K, E[p^∞]) → H¹(K, E[p^∞])` is
  injective (inflation–restriction; uses `E[p^∞] ⊆ E(F_Σ)`, which holds
  because `Σ` contains `p`, the bad primes and the archimedean primes);
* `hcompat` — inflation is compatible with the local restrictions at `v ∈ Σ`;
* `htriv` — at `v ∉ Σ` (good reduction, `v ∤ p`) every inflated class is
  unramified, hence lies in `im(κ_v)`;
* `hexact` — inflation–restriction exactness:
  `im(infl) = ker(H¹(K, E[p^∞]) → H¹(F_Σ, E[p^∞]))`;
* `hselres` — the standard key input: a class satisfying all the local Selmer
  conditions restricts to `0` in `H¹(F_Σ, E[p^∞])` (such a class is
  unramified outside `Σ`, so the abelian extension of `F_Σ` it cuts out is
  unramified outside `Σ` and hence trivial by maximality of `F_Σ`).

No hypothesis states the conclusion's hard inclusion
`Sel_E(K)_p ⊆ im(infl)` outright: the proof obligation is the assembly of the
book's argument — `⊆` from `hcompat` + `htriv`, and `⊇` by lifting a Selmer
class along `hexact` using `hselres`, then checking via `hcompat` that the
lift satisfies the `Σ`-local conditions. -/
theorem ex_2_9 {p : ℕ} [Fact p.Prime] {ι : Type} {H1E : Type}
    {H1Eloc : ι → Type} {EKvQZp : ι → Type} [AddCommGroup H1E]
    [∀ v, AddCommGroup (H1Eloc v)] [∀ v, AddCommGroup (EKvQZp v)]
    (res : ∀ v, H1E →+ H1Eloc v) (kappaLoc : ∀ v, EKvQZp v →+ H1Eloc v)
    {H1Sigma : Type} [AddCommGroup H1Sigma]  -- `H¹(F_Σ/K, E[p^∞])`
    {H1FSigma : Type} [AddCommGroup H1FSigma]  -- `H¹(F_Σ, E[p^∞])`
    (Sigma : Set ι)  -- the primes `η ∈ Σ_K`
    (resSigma : ∀ v, H1Sigma →+ H1Eloc v)
    (infl : H1Sigma →+ H1E)  -- the inflation `H¹(F_Σ/K, E[p^∞]) → H¹(K, E[p^∞])`
    (resFSigma : H1E →+ H1FSigma)  -- the restriction `H¹(K, E[p^∞]) → H¹(F_Σ, E[p^∞])`
    -- `infl` is injective:
    (hinfl_inj : Function.Injective infl)
    -- and compatible with the local restrictions at the primes `v ∈ Σ`:
    (hcompat : ∀ v ∈ Sigma, (res v).comp infl = resSigma v)
    -- while at `v ∉ Σ` the restriction of an inflated class lies in `im(κ_v)`:
    (htriv : ∀ v ∉ Sigma, ∀ x : H1Sigma, res v (infl x) ∈ (kappaLoc v).range)
    -- inflation–restriction exactness: `im(infl) = ker(H¹(K) → H¹(F_Σ))`:
    (hexact : Function.Exact infl resFSigma)
    -- classes satisfying the Selmer local conditions restrict to `0` over `F_Σ`:
    (hselres : ∀ x : H1E, x ∈ def_2_Sel_p_primary res kappaLoc → resFSigma x = 0) :
    (selmerSigma Sigma resSigma kappaLoc).map infl = def_2_Sel_p_primary res kappaLoc := by
  ext x
  constructor
  · intro hx
    rcases AddSubgroup.mem_map.mp hx with ⟨y, hy, hxy⟩
    change ∀ v, res v x ∈ (kappaLoc v).range
    intro v
    by_cases hv : v ∈ Sigma
    · have hc : res v (infl y) = resSigma v y := by
        simpa using DFunLike.congr_fun (hcompat v hv) y
      rw [← hxy, hc]
      exact hy v hv
    · have ht := htriv v hv y
      rw [hxy] at ht
      exact ht
  · intro hx
    have hzero : resFSigma x = 0 := hselres x hx
    have hxrange : x ∈ Set.range infl := (hexact x).mp hzero
    rcases hxrange with ⟨y, hxy⟩
    apply AddSubgroup.mem_map.mpr
    refine ⟨y, ?_, hxy⟩
    change ∀ v ∈ Sigma, resSigma v y ∈ (kappaLoc v).range
    intro v hv
    have hc : resSigma v y = res v (infl y) := by
      simpa using (DFunLike.congr_fun (hcompat v hv) y).symm
    rw [hc, hxy]
    exact hx v

end Greenberg_2_9_ex

end Greenberg.IwasawaBenchmark
