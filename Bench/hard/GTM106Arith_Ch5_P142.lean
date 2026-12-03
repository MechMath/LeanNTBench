/- @problem
id:          NT-0180
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P142
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch5_P142.lean
status:      in-review
targets:     thm_2_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/190
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch5_P142


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ### The endomorphism ring with its degree quadratic form -/

/-- Shell: the **endomorphism ring** `End(E)` of an elliptic curve, as an abstract
ring equipped with the degree map `deg : End(E) → ℤ` (a positive definite
quadratic form, III.6.3) and the identity endomorphism `[1]`.

FIDELITY: Mathlib (v4.29.1) has no endomorphism-ring API for `WeierstrassCurve`, so
we package `End(E)` as a ring with its degree form.  This is exactly the data the
chapter manipulates in §1-§3. -/
structure EndRing (F : Type*) [Field F] (W : WeierstrassCurve F) where
  /-- Carrier of the endomorphism ring. -/
  carrier : Type*
  /-- The ring structure on `End(E)`. -/
  [ring : Ring carrier]
  /-- The degree map `deg : End(E) → ℤ`, a positive definite quadratic form. -/
  deg : carrier → ℤ
  /-- `deg` is nonnegative: it is a positive definite quadratic form (III.6.3). -/
  deg_nonneg : ∀ ψ, 0 ≤ deg ψ
  /-- `deg ψ = 0 ↔ ψ = 0`: positive definiteness. -/
  deg_eq_zero : ∀ ψ, deg ψ = 0 ↔ ψ = 0

attribute [instance] EndRing.ring

/-! ### The Frobenius endomorphism (genuine `q`-power coordinate map) -/

/-- The **`q`-power map** `x ↦ x^q` (`q = #F`) as a genuine `F`-algebra endomorphism of an
`F`-algebra field `K` of exponential characteristic `p` with `q = p^k`.  It is the iterated
Frobenius ring hom `iterateFrobenius K p k`, and it fixes `F` pointwise (since `a^q = a` in the
finite field `F`), so it is genuinely `F`-linear.  This is the field automorphism underlying the
`q`-power Frobenius endomorphism of `E`.

This is a real construction (no `sorry`): its `F`-linearity is `FiniteField.pow_card`. -/
noncomputable def qpowAlgHom (F : Type*) [Field F] [Fintype F] (K : Type*) [Field K] [Algebra F K]
    (p k : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ k) : K →ₐ[F] K where
  toRingHom := iterateFrobenius K p k
  commutes' := by
    intro a
    show iterateFrobenius K p k (algebraMap F K a) = algebraMap F K a
    rw [iterateFrobenius_def, ← hq, ← map_pow, FiniteField.pow_card]

/-- The **genuine `q`-power Frobenius endomorphism** `φ : (x,y) ↦ (x^q,y^q)` on the points of
`W` over an `F`-algebra field `K`, as an honest `AddMonoidHom`.  It is obtained from the real
Mathlib API `WeierstrassCurve.Affine.Point.map` applied to the `q`-power `F`-algebra
endomorphism `qpowAlgHom`; in particular it is genuinely additive (`φ(P+Q)=φ(P)+φ(Q)`).

Over `K = F̄` (algebraic closure) this is the classical Frobenius of (III.4.6); it is the
identity on the `𝔽_q`-rational points `W(F)` but moves points in proper extensions, so its
degree is `q`, not `1`.  No `sorry`: the whole map is built from genuine Mathlib defs. -/
noncomputable def frobeniusPoint (F : Type*) [Field F] [Fintype F] (W : WeierstrassCurve F)
    (K : Type*) [Field K] [Algebra F K] (p k : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ k) :
    (W.baseChange K).toAffine.Point →+ (W.baseChange K).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := F) (qpowAlgHom F K p k hq)

/-- The **`q`-power Frobenius endomorphism** `φ ∈ End(E)` of `W/𝔽_q`, tied genuinely to the
`q`-power coordinate map.

Instead of a free element of an opaque ring, we record a genuine **action** of `End(E)` on the
points of `W` over an extension `K/F` (e.g. the algebraic closure `F̄`) as a ring homomorphism
`act : End(E) →+* AddMonoid.End (W(K))`, together with the witness `frob_spec` pinning `frob`'s
action to the *genuine* `q`-power Frobenius `frobeniusPoint`.  Thus `φ` is not abstract: it acts
as `(x,y) ↦ (x^q,y^q)`, and the ring equation `φ² - aφ + q = 0` of `thm_2_3_1(b)`, pushed
through the ring hom `act`, becomes the genuine point-level identity
`frobeniusPoint² - a·frobeniusPoint + q·id = 0`.

FIDELITY: Mathlib v4.29.1 has no endomorphism-ring API for `WeierstrassCurve`, so `End(E)`
itself stays packaged as `EndRing`; but `frob` is now genuinely the `q`-power Frobenius via its
action `act`, not a free degree-`q` element.  The base field, prime `p`, exponent `k`, and
`q = p^k = #F` are carried as honest data. -/
structure FrobData (q : ℕ) {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    (E : EndRing F W) where
  /-- An algebraic closure containing the geometric points of the curve. -/
  K : Type*
  [field : Field K]
  [algebra : Algebra F K]
  [algClosed : IsAlgClosed K]
  /-- The prime `p = char 𝔽_q` and exponent `k`, with `q = p^k = #F`. -/
  p : ℕ
  /-- The exponent `k` with `#F = p^k`. -/
  k : ℕ
  [expChar : ExpChar K p]
  /-- `#F = p^k`. -/
  hpk : Fintype.card F = p ^ k
  /-- `#F = q`. -/
  hq : Fintype.card F = q
  /-- The genuine action of `End(E)` on the points `W(K)`, as a ring homomorphism. -/
  act : E.carrier →+* AddMonoid.End ((W.baseChange K).toAffine.Point)
  /-- An endomorphism is determined by its action on all geometric points. -/
  act_inj : Function.Injective act
  /-- The Frobenius endomorphism `φ ∈ End(E)`. -/
  frob : E.carrier
  /-- **The genuine tie**: `φ` acts on points as the `q`-power coordinate map `(x,y)↦(x^q,y^q)`,
  i.e. `act frob = frobeniusPoint`.  (FALSE for an arbitrary `frob`; this is what makes `frob`
  the genuine Frobenius and not a free element.) -/
  frob_spec : act frob = frobeniusPoint F W K p k hpk
  /-- `deg φ = q` (III.4.10c / II.2.11c). -/
  deg_frob : E.deg frob = q

/-! ## V.2  The Weil Conjectures -/

/-- **(V.2.3.1) Theorem.** Let `E/𝔽_q` be an elliptic curve, `φ` the `q`-power
Frobenius endomorphism, and `a = q + 1 - #E(𝔽_q)`.

(a) Let `α, β ∈ ℂ` be the roots of `T² - aT + q`. Then `α, β` are complex
conjugates with `|α| = |β| = √q`, and for every `n ≥ 1`,
`#E(𝔽_{q^n}) = q^n + 1 - α^n - β^n`.

(b) The Frobenius satisfies `φ² - aφ + q = 0` in `End(E)`.

FIDELITY: `#E(𝔽_{q^n})` is recorded through a family `count : ℕ → ℕ` that is
genuinely tied to the curve: the spec `hcount` pins `count n` to the actual
cardinality `#E(𝔽_{q^n}) = Nat.card (W.baseChange Fn).toAffine.Point` over a
degree-`n` extension `Fn/F` (`Module.finrank F Fn = n`), via
`WeierstrassCurve.baseChange`; in particular `count 1 = #E(𝔽_q)`.

`φ` is now the **genuine** `q`-power Frobenius: `FrobData` carries a ring-hom action
`act : End(E) →+* AddMonoid.End (W(K))` of `End(E)` on the points over an extension `K/F`,
and `frob_spec` pins `act frob` to `frobeniusPoint`, the real `q`-power coordinate map
`(x,y) ↦ (x^q,y^q)` built from `WeierstrassCurve.Affine.Point.map` (no `sorry`).  Because
`act` is a ring homomorphism, the ring equation `φ² - aφ + q = 0` in `End(E)`, pushed
through `act`, is the genuine point-level identity
`frobeniusPoint² - a·frobeniusPoint + q·id = 0`; with `deg φ = q` recorded by `deg_frob`. -/
theorem thm_2_3_1 (q : ℕ) {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (E : EndRing F W) (Φ : FrobData q W E)
    (count : ℕ → ℕ)
    (hcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          count n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hcount1 : count 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point) :
    -- (a)
    (∃ α β : ℂ,
      (Polynomial.X ^ 2 - Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (q : ℂ)
        = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) ∧
      α = (starRingEnd ℂ) β ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q ∧
      ∀ n : ℕ, 1 ≤ n → (count n : ℂ) = (q : ℂ) ^ n + 1 - α ^ n - β ^ n) ∧
    -- (b)
    (Φ.frob ^ 2 - (a : E.carrier) * Φ.frob + (q : E.carrier) = 0) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch5

end GTM106Arith_Ch5_P142
