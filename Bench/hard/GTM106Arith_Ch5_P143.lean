/- @problem
id:          NT-0181
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P143
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch5_P143.lean
status:      in-review
targets:     thm_2_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/191
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch5_P143


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ### Smooth projective varieties and their zeta functions -/

/-- Shell: a **smooth projective variety `V/𝔽_q`** of dimension `N`, recorded by its
sequence of point counts `pointCount n = #V(𝔽_{q^n})` over the degree-`n` extension
(`n ≥ 1`) and its dimension.  This is exactly the arithmetic data on which the
zeta function and the Weil conjectures depend.

FIDELITY: Mathlib has no general projective varieties over `𝔽_q`; the only datum
the chapter uses about `V` is the family `(#V(𝔽_{q^n}))_{n≥1}`, which we carry
directly, together with `dim = N`. -/
structure SmoothProjVariety (q : ℕ) where
  /-- The base field cardinality is `q`. -/
  baseCard : ℕ := q
  /-- Dimension `N` of `V`. -/
  dim : ℕ
  /-- `pointCount n = #V(𝔽_{q^n})`. -/
  pointCount : ℕ → ℕ

/-- The inner series `∑_{n≥1} #V(𝔽_{q^n}) · Tⁿ/n  ∈ ℚ⟦T⟧`, i.e. `log Z(V/𝔽_q;T)`.
This is the series of which the zeta function is the formal exponential. -/
noncomputable def logZetaSeries {q : ℕ} (V : SmoothProjVariety q) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (V.pointCount n : ℚ) / n

/-- **Definition (V §2).** The *zeta function* of `V/𝔽_q` is the power series

`Z(V/𝔽_q;T) = exp(∑_{n≥1} #V(𝔽_{q^n}) Tⁿ/n) ∈ ℚ⟦T⟧`.

A power series `Z ∈ ℚ⟦T⟧` *is* the zeta function of `V` exactly when it has
constant term `1` and satisfies the differential equation `Z' = Z · L'`, where
`L = logZetaSeries V`; this is the formal statement of `Z = exp(L)`. -/
def IsZetaFunction {q : ℕ} (V : SmoothProjVariety q) (Z : ℚ⟦X⟧) : Prop :=
  PowerSeries.constantCoeff Z = 1 ∧
    Z.derivativeFun = Z * (logZetaSeries V).derivativeFun

/-- **(V.2.4) Theorem.** Let `E/𝔽_q` be an elliptic curve and `a = q + 1 - #E(𝔽_q)`
the trace of Frobenius. Then
`Z(E/𝔽_q;T) = (1 - aT + qT²)/((1-T)(1-qT))`. Further
`Z(E/𝔽_q; 1/(qT)) = Z(E/𝔽_q;T)`, and `1 - aT + qT² = (1-αT)(1-βT)` with
`|α| = |β| = √q`.

FIDELITY: the zeta function is now tied to a **genuine elliptic curve `E/𝔽_q`**, no
longer an untethered `SmoothProjVariety`.  We carry an honest finite field `F` with
`#F = q` and an elliptic curve `W : WeierstrassCurve F` (`[W.IsElliptic]`), and pin the
point-count sequence `V.pointCount` of `V` to the *genuine* base-change cardinalities of
`E` via `hVcount`: for every `n ≥ 1` there is a degree-`n` extension `Fn/F`
(`Module.finrank F Fn = n`) with `V.pointCount n = #E(𝔽_{q^n})
= Nat.card (W.baseChange Fn).toAffine.Point` (mirroring `thm_2_3_1`'s `hcount`), and
`hVcount1` records `V.pointCount 1 = #E(𝔽_q)`.  The integer `a` is no longer free: `ha`
pins it to the genuine trace of Frobenius `a = q + 1 - #E(𝔽_q)
= q + 1 - Nat.card W.toAffine.Point`, exactly as in `thm_2_3_1`.  Thus the closed rational
form `(1 - aT + qT²)/((1-T)(1-qT))` and `‖α‖ = ‖β‖ = √q` are stated for the zeta function
of a real curve, where they hold, not for an arbitrary dimension-1 point-count sequence
(for which they would be false).

The closed form `Z = (1 - aT + qT²)/((1-T)(1-qT))` is stated as the
power-series identity `((1-T)(1-qT)) · Z = 1 - aT + qT²` (both sides coerced from
`ℚ[T]`; the denominator is a unit in `ℚ⟦T⟧` since its constant term is `1`).

The functional equation `Z(1/(qT)) = Z(T)` is now stated as a genuine property of
the zeta function `Z` itself, via its rational-function form `Zrat : RatFunc ℚ`.
Writing `Np = 1 - aT + qT²` and `Dp = (1-T)(1-qT)`, the conjunct asserts the
existence of `Zrat` with three linked properties:
  * `Zrat = Np/Dp` (the genuine quotient in the field `RatFunc ℚ`);
  * `Zrat` *is* the rational form of `Z`: the image of `Z` under the canonical ring
    map `ℚ⟦T⟧ → LaurentSeries ℚ` (`HahnSeries.ofPowerSeries ℤ ℚ`) equals the image
    of `Zrat` under the canonical embedding `RatFunc ℚ ↪ LaurentSeries ℚ`, i.e. `Z`
    and `Zrat` are equal inside the common overring `LaurentSeries ℚ` (this is
    exactly clause (i) read in the fraction field, and is FALSE unless `Z` really is
    the rational form);
  * `Zrat` is invariant under `T ↦ 1/(qT)`: the genuine field equality
    `Np(1/(qT))/Dp(1/(qT)) = Zrat` in `RatFunc ℚ` (substitution via
    `Polynomial.aeval` at `(C q · X)⁻¹`, divided, not cross-multiplied).
The LaurentSeries bridge (second bullet) pins `Zrat` to `Z` *non-vacuously*:
`HahnSeries.ofPowerSeries ℤ ℚ` and `RatFunc ℚ ↪ LaurentSeries ℚ` are injective, so
that clause forces `Z` to equal the rational form `Np/Dp` (it is false for an
arbitrary `Z`).  FIDELITY — the functional equation is, mathematically, a
*consequence of rationality*, not an independent constraint: once `Z = Np/Dp`, its
invariance under `T ↦ 1/(qT)` is automatic, because `Np` and `Dp` each scale by the
same factor `qT²` (`Np(1/(qT)) = Np(T)/(qT²)`, `Dp(1/(qT)) = Dp(T)/(qT²)`), so the
third bullet holds for every `a, q`.  We therefore state it as a property of `Z`'s
rational form — exactly as the book lists it as a property following from the closed
form — tied to `Z` via the LaurentSeries bridge; it is not, and cannot be, an extra
constraint on an unconstrained `Z`.  (There is no direct `ℚ⟦T⟧ → RatFunc ℚ` ring map
in Mathlib v4.29.1 — a power series need not be rational — so the tie to `Z` is made
through the common overring `LaurentSeries ℚ`, the closest faithful encoding
available.)

The factorization `1 - aT + qT² = (1-αT)(1-βT)` with `|α| = |β| = √q` keeps full
strength over `ℂ`. -/
theorem thm_2_4 (q : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (V : SmoothProjVariety q) (hdim : V.dim = 1)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z)
    (hVcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          V.pointCount n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hVcount1 : V.pointCount 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point) :
    ∃ (α β : ℂ),
      -- closed rational form, as a power-series identity
      ((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
          Polynomial ℚ) : ℚ⟦X⟧) * Z
        = ((1 - Polynomial.C (a : ℚ) * Polynomial.X
            + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) : ℚ⟦X⟧)) ∧
      -- genuine functional equation Z(1/(qT)) = Z(T): the rational form `Zrat` of Z
      -- (Np/Dp, tied to Z via the LaurentSeries embedding) is invariant under T ↦ 1/(qT)
      (∃ Zrat : RatFunc ℚ,
        -- Zrat is the rational function Np/Dp ...
        Zrat =
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2)
              / algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ∧
        -- ... and it IS the rational form of Z: Z and Zrat agree inside the common
        -- overring LaurentSeries ℚ (this is clause (i) read in the fraction field)
        (HahnSeries.ofPowerSeries ℤ ℚ) Z = (Zrat : LaurentSeries ℚ) ∧
        -- the functional equation: Zrat is invariant under T ↦ 1/(qT)
          (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ))
              / (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
                  Polynomial ℚ))
            = Zrat) ∧
      -- factorization 1 - aT + qT² = (1-αT)(1-βT) with |α|=|β|=√q
      ((1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X
          + Polynomial.C (q : ℂ) * Polynomial.X ^ 2
        = (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch5

end GTM106Arith_Ch5_P143
