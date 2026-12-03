/- @problem
id:          NT-0180
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 5, P142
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


/-! Inlined proof component: NT0180Reduction. -/
section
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


namespace NT0180

/-- The complex-root conclusion from the integral Hasse inequality. -/
lemma complex_roots (q : ℕ) (a : ℤ) (h : a ^ 2 ≤ 4 * (q : ℤ)) :
    ∃ α β : ℂ,
      α + β = a ∧ α * β = q ∧
      α = (starRingEnd ℂ) β ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  have hR : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
  let b := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
  have hb : b ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 :=
    Real.sq_sqrt (by linarith)
  let α : ℂ := ⟨(a : ℝ) / 2, b / 2⟩
  let β : ℂ := ⟨(a : ℝ) / 2, -b / 2⟩
  have hs : α + β = (a : ℂ) := by
    apply Complex.ext <;> simp [α, β] <;> ring
  have hp : α * β = (q : ℂ) := by
    apply Complex.ext <;> simp [α, β, Complex.mul_re, Complex.mul_im]
    · nlinarith [hb]
    · ring
  have hα : Complex.normSq α = (q : ℝ) := by
    simp [Complex.normSq_apply, α]
    nlinarith [hb]
  have hβ : Complex.normSq β = (q : ℝ) := by
    simp [Complex.normSq_apply, β]
    nlinarith [hb]
  refine ⟨α, β, hs, hp, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [α, β] <;> ring
  · rw [Complex.norm_def, hα]
  · rw [Complex.norm_def, hβ]

lemma quadratic_factorization (a : ℤ) (q : ℕ) (α β : ℂ)
    (hs : α + β = a) (hp : α * β = q) :
    Polynomial.X ^ 2 - Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (q : ℂ) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
  rw [← hs, ← hp, map_add, map_mul]
  ring

lemma qpowAlgHom_apply (F : Type*) [Field F] [Fintype F]
    (K : Type*) [Field K] [Algebra F K]
    (p k : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ k) (z : K) :
    qpowAlgHom F K p k hq z = z ^ Fintype.card F := by
  change iterateFrobenius K p k z = z ^ Fintype.card F
  rw [iterateFrobenius_def, hq]

end NT0180
end GTM106.NumberTheoryBenchmark.Ch5
end GTM106Arith_Ch5_P142

end

/-! Inlined proof component: NT0180FrobeniusVerified. -/
section

set_option linter.unusedSectionVars false

/-!
NT0180, continuation 2: explicit regular Frobenius geometry.
The Common definitions below are copied inline with their original namespaces
from PolynomialMorphism.lean and RegularCurveMap.lean. No proof is added to Common.
-/
namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarPolynomialMorphism : DecidableEq Kbar := Classical.decEq Kbar

/-- The standard projective representative of a geometric Weierstrass point. -/
def pointCoordinates : E₁⟮Kbar⟯ → Fin 3 → Kbar
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

/-- Evaluate homogeneous coordinate forms defined over `K` at a geometric
projective representative. -/
def evaluateForms (forms : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) : Fin 3 → Kbar :=
  fun i => MvPolynomial.eval₂ (algebraMap K Kbar) P (forms i)


end LeanNTBench.EllipticCurve

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarRegularCurveMap : DecidableEq Kbar := Classical.decEq Kbar

/-- A regular map given locally by homogeneous coordinate forms over the base field.
No group law preservation or kernel finiteness is included. -/
structure RegularCurveMap where
  toFun : E₁⟮Kbar⟯ → E₂⟮Kbar⟯
  localFormula : ∀ P : E₁⟮Kbar⟯,
    ∃ (openForm : MvPolynomial (Fin 3) K) (openDegree formDegree : ℕ)
      (forms : Fin 3 → MvPolynomial (Fin 3) K),
      openForm.IsHomogeneous openDegree ∧
      (∀ i, (forms i).IsHomogeneous formDegree) ∧
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ P) openForm ≠ 0 ∧
      ∀ Q : E₁⟮Kbar⟯,
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) openForm ≠ 0 →
        (E₂.baseChange Kbar).toProjective.Nonsingular
          (evaluateForms forms (pointCoordinates E₁ Q)) ∧
        (WeierstrassCurve.Projective.Point.fromAffine (toFun Q)).point =
          (⟦evaluateForms forms (pointCoordinates E₁ Q)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar)

end LeanNTBench.EllipticCurve

namespace NT0180Geometry

open WeierstrassCurve LeanNTBench.EllipticCurve
open scoped Classical

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F)

noncomputable def frobeniusHom :
    (W.baseChange K).toAffine.Point →+ (W.baseChange K).toAffine.Point :=
  Affine.Point.map (W' := W) (S := F) (FiniteField.frobeniusAlgHom F K)

noncomputable def frobeniusForms (i : Fin 3) : MvPolynomial (Fin 3) F :=
  MvPolynomial.X i ^ Fintype.card F

lemma frobeniusForms_homogeneous (i : Fin 3) :
    (frobeniusForms (F := F) i).IsHomogeneous (Fintype.card F) := by
  simpa [frobeniusForms] using (MvPolynomial.isHomogeneous_X (R := F) i).pow (Fintype.card F)

lemma evaluate_frobeniusForms (P : Fin 3 → K) :
    evaluateForms (frobeniusForms (F := F)) P = fun i => P i ^ Fintype.card F := by
  ext i
  simp [evaluateForms, frobeniusForms]

lemma coordinates_frobenius (P : (W.baseChange K).toAffine.Point) :
    pointCoordinates W (frobeniusHom W P) =
      evaluateForms (frobeniusForms (F := F)) (pointCoordinates W P) := by
  rw [evaluate_frobeniusForms]
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  cases P with
  | zero =>
    change (![0, 1, 0] : Fin 3 → K) = fun i => (![0, 1, 0] : Fin 3 → K) i ^ Fintype.card F
    ext i
    fin_cases i <;> simp [hq]
  | some x y h =>
    ext i
    fin_cases i <;> simp [pointCoordinates, frobeniusHom, Affine.Point.map_some,
      FiniteField.frobeniusAlgHom_apply]

/-- Copied from NT0189's chart construction, with attribution preserved. -/
lemma coordinates_nonsingular (P : (W.baseChange K).toAffine.Point) :
    (W.baseChange K).toProjective.Nonsingular (pointCoordinates W P) := by
  cases P with
  | zero => exact Projective.nonsingular_zero
  | some x y h => exact (Projective.nonsingular_some ..).mpr h

lemma fromAffine_coordinates (P : (W.baseChange K).toAffine.Point) :
    (Projective.Point.fromAffine P).point =
      (⟦pointCoordinates W P⟧ : Projective.PointClass K) := by
  cases P <;> rfl

/-- The q-power coordinate endomorphism is a regular projective map, with the
single global homogeneous presentation `[X^q:Y^q:Z^q]`. -/
noncomputable def frobeniusRegular : RegularCurveMap (Kbar := K) W W where
  toFun := frobeniusHom W
  localFormula P := by
    refine ⟨1, 0, Fintype.card F, frobeniusForms,
      MvPolynomial.isHomogeneous_one (Fin 3) F, frobeniusForms_homogeneous, ?_, ?_⟩
    · simp
    · intro Q _
      rw [← coordinates_frobenius]
      exact ⟨coordinates_nonsingular W _, fromAffine_coordinates W _⟩

lemma frobeniusHom_injective : Function.Injective (frobeniusHom (K := K) W) :=
  Affine.Point.map_injective _


end NT0180Geometry

/-! Definitions copied inline from Common/EllipticCurve/FunctionFieldPullback.lean with attribution. -/
namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (E₁ E₂ : WeierstrassCurve K)
    [E₁.IsElliptic] [E₂.IsElliptic]

/-- Restrict a homogeneous form on the projective plane to the affine chart
`Z = 1` of the source Weierstrass curve. -/
noncomputable def dehomogenize :
    MvPolynomial (Fin 3) K →ₐ[K] E₁.toAffine.CoordinateRing :=
  MvPolynomial.aeval ![
    WeierstrassCurve.Affine.CoordinateRing.mk E₁.toAffine (Polynomial.C Polynomial.X),
    WeierstrassCurve.Affine.CoordinateRing.mk E₁.toAffine Polynomial.X,
    1]

/-- The generic affine coordinates of a projective polynomial triple on a
chart where its third coordinate does not vanish. -/
noncomputable def rationalCoordinatesOfForms
    (forms : Fin 3 → MvPolynomial (Fin 3) K) :
    E₁.toAffine.FunctionField × E₁.toAffine.FunctionField :=
  let f i : E₁.toAffine.FunctionField :=
    algebraMap E₁.toAffine.CoordinateRing E₁.toAffine.FunctionField
      (dehomogenize E₁ (forms i))
  (f 0 / f 2, f 1 / f 2)

/-- The pullback on affine coordinate rings determined by rational functions
`x'` and `y'` on the source satisfying the target Weierstrass equation. -/
noncomputable def coordinateRingPullback
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y') :
    E₂.toAffine.CoordinateRing →+* E₁.toAffine.FunctionField :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap K E₁.toAffine.FunctionField) x') y' (by
      have hh := hxy
      rw [WeierstrassCurve.Affine.Equation] at hh
      simpa [Polynomial.eval₂_eval₂RingHom_apply,
        WeierstrassCurve.Affine.map_polynomial] using hh)

/-- A nonconstant rational curve map induces an embedding of the target
function field into the source function field once the coordinate-ring
pullback is known to be injective. -/
noncomputable def functionFieldPullback
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy)) :
    E₂.toAffine.FunctionField →+* E₁.toAffine.FunctionField :=
  IsFractionRing.lift hinj

/-- Finiteness of the function-field extension induced by the rational
coordinate map. -/
def FunctionFieldFinite
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy)) : Prop :=
  letI : Algebra E₂.toAffine.FunctionField E₁.toAffine.FunctionField :=
    (functionFieldPullback E₁ E₂ x' y' hxy hinj).toAlgebra
  Module.Finite E₂.toAffine.FunctionField E₁.toAffine.FunctionField

/-- The algebraic degree of a finite curve map, computed as the degree of
its induced extension of function fields. -/
noncomputable def functionFieldDegree
    (x' y' : E₁.toAffine.FunctionField)
    (hxy : (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback E₁ E₂ x' y' hxy))
    (_hfinite : FunctionFieldFinite E₁ E₂ x' y' hxy hinj) : ℕ := by
  letI : Algebra E₂.toAffine.FunctionField E₁.toAffine.FunctionField :=
    (functionFieldPullback E₁ E₂ x' y' hxy hinj).toAlgebra
  exact Module.finrank E₂.toAffine.FunctionField E₁.toAffine.FunctionField

end LeanNTBench.EllipticCurve

/-! Definitions copied inline from Common/EllipticCurve/CurveMorphismDegree.lean with attribution. -/
namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine
open WeierstrassCurve.Projective

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E₁ E₂ : WeierstrassCurve K) [E₁.IsElliptic] [E₂.IsElliptic]

noncomputable local instance instDecidableEqKbarCurveMorphismDegree : DecidableEq Kbar := Classical.decEq Kbar

/-- A nonempty affine chart of a regular map, together with the actual finite
extension induced by its rational coordinate functions. Chart agreement ties
the function-field degree to the given point map. No fiber or kernel property
is included. -/
structure CurveMorphismDegreeData
    (φ : RegularCurveMap (Kbar := Kbar) E₁ E₂) where
  genericOpenForm : MvPolynomial (Fin 3) K
  genericOpenDegree : ℕ
  genericOpenHomogeneous : genericOpenForm.IsHomogeneous genericOpenDegree
  genericForms : Fin 3 → MvPolynomial (Fin 3) K
  genericFormDegree : ℕ
  genericFormsHomogeneous : ∀ i, (genericForms i).IsHomogeneous genericFormDegree
  genericOpenNonempty : ∃ P : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ P) genericOpenForm ≠ 0
  genericAgreement : ∀ Q : E₁⟮Kbar⟯,
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates E₁ Q) genericOpenForm ≠ 0 →
    (E₂.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms genericForms (pointCoordinates E₁ Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (φ.toFun Q)).point =
      (⟦evaluateForms genericForms (pointCoordinates E₁ Q)⟧ :
        WeierstrassCurve.Projective.PointClass Kbar)
  genericDenominatorNonzero :
    algebraMap E₁.toAffine.CoordinateRing E₁.toAffine.FunctionField
      (dehomogenize E₁ (genericForms 2)) ≠ 0
  genericEquation :
    (E₂.baseChange E₁.toAffine.FunctionField).toAffine.Equation
      (rationalCoordinatesOfForms E₁ genericForms).1
      (rationalCoordinatesOfForms E₁ genericForms).2
  genericInjective : Function.Injective
    (coordinateRingPullback E₁ E₂
      (rationalCoordinatesOfForms E₁ genericForms).1
      (rationalCoordinatesOfForms E₁ genericForms).2 genericEquation)
  genericFinite : FunctionFieldFinite E₁ E₂
    (rationalCoordinatesOfForms E₁ genericForms).1
    (rationalCoordinatesOfForms E₁ genericForms).2
    genericEquation genericInjective

/-- Degree computed from the induced finite extension of function fields. -/
noncomputable def CurveMorphismDegreeData.degree
    {φ : RegularCurveMap (Kbar := Kbar) E₁ E₂}
    (d : CurveMorphismDegreeData E₁ E₂ φ) : ℕ :=
  functionFieldDegree E₁ E₂
    (rationalCoordinatesOfForms E₁ d.genericForms).1
    (rationalCoordinatesOfForms E₁ d.genericForms).2
    d.genericEquation d.genericInjective d.genericFinite

end LeanNTBench.EllipticCurve


/-! NT0180 continuation 2: actual function-field degree of finite-field Frobenius.
The field-range tower lemma is copied inline from NT0190FieldRangeDegree.lean,
retaining its namespace and attribution. No scratch imports are used. -/
namespace NT0190FieldRangeDegree

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The image extension of a self-embedding has the degree computed on any
finite-degree intermediate field carried into itself by the embedding. -/
theorem finrank_fieldRange_eq_finrank_map
    (e : F →ₐ[K] F) (S : IntermediateField K F) (hmap : S.map e ≤ S)
    [FiniteDimensional S F] :
    letI : Algebra (S.map e) S := (IntermediateField.inclusion hmap).toAlgebra
    Module.finrank e.fieldRange F = Module.finrank (S.map e) S := by
  let T := S.map e
  let J := e.fieldRange
  letI : Algebra T S := (IntermediateField.inclusion hmap).toAlgebra
  letI : IsScalarTower T S F := IsScalarTower.of_algebraMap_eq' rfl
  have hTJ : T ≤ J := by
    intro y hy
    change ∃ x ∈ S, e x = y at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hxy⟩
  letI : Algebra T J := (IntermediateField.inclusion hTJ).toAlgebra
  letI : IsScalarTower T J F := IsScalarTower.of_algebraMap_eq' rfl
  let eS : S ≃+* T := (IntermediateField.equivMap S e).toRingEquiv
  let eF : F ≃+* J := (AlgEquiv.ofInjective e e.injective).toRingEquiv
  have hsq : (algebraMap T J).comp eS.toRingHom =
      eF.toRingHom.comp (algebraMap S F) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    rfl
  have hdeg : Module.finrank S F = Module.finrank T J :=
    Algebra.finrank_eq_of_equiv_equiv eS eF hsq
  have hpos : 0 < Module.finrank S F := Module.finrank_pos
  have h1 := Module.finrank_mul_finrank T J F
  have h2 := Module.finrank_mul_finrank T S F
  change Module.finrank J F = Module.finrank T S
  apply mul_left_cancel₀ (Nat.ne_of_gt hpos)
  rw [← hdeg] at h1
  exact h1.trans (by simpa only [mul_comm] using h2.symm)

end NT0190FieldRangeDegree

namespace NT0180Geometry

open Polynomial
open scoped IntermediateField

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

lemma relfinrank_adjoin_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x : L) (hx : Transcendental F x) (m : ℕ) :
    IntermediateField.relfinrank (IntermediateField.adjoin F {x ^ m})
      (IntermediateField.adjoin F {x}) = m := by
  let S := IntermediateField.adjoin F {x}
  let e := RatFunc.algEquivOfTranscendental x hx
  let φ : RatFunc F →ₐ[F] L := S.val.comp e.toAlgHom
  have htop : (⊤ : IntermediateField F (RatFunc F)).map φ = S := by
    ext y
    constructor
    · rintro ⟨r, _, rfl⟩
      exact (e r).property
    · intro hy
      obtain ⟨r, hr⟩ := e.surjective ⟨y, hy⟩
      exact ⟨r, trivial, congrArg Subtype.val hr⟩
  have hxφ : φ RatFunc.X = x := by
    simp [φ, e, RatFunc.algEquivOfTranscendental_X]
  have hmφ : φ (RatFunc.X ^ m) = x ^ m := by rw [map_pow, hxφ]
  have h := IntermediateField.relfinrank_map_map
    (IntermediateField.adjoin F {(RatFunc.X : RatFunc F) ^ m})
    (⊤ : IntermediateField F (RatFunc F)) φ
  rw [IntermediateField.adjoin_map, Set.image_singleton, hmφ, htop,
    IntermediateField.relfinrank_top_right] at h
  rw [h, RatFunc.finrank_eq_max_natDegree]
  rw [← RatFunc.algebraMap_X, ← map_pow]
  simp only [RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    Polynomial.natDegree_X_pow, Polynomial.natDegree_one, max_eq_left (Nat.zero_le m)]

/-- The degree of a power self-embedding is determined on any rational
subfield of finite index. This avoids algebraic-closure hypotheses. -/
lemma finrank_fieldRange_of_power {F L : Type*} [Field F] [Field L] [Algebra F L]
    (e : L →ₐ[F] L) (x : L) (hx : Transcendental F x) (m : ℕ)
    (he : e x = x ^ m)
    [FiniteDimensional (IntermediateField.adjoin F {x}) L] :
    Module.finrank e.fieldRange L = m := by
  let S := IntermediateField.adjoin F {x}
  have hmap : S.map e ≤ S := by
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.image_singleton, Set.singleton_subset_iff, he]
    exact pow_mem (IntermediateField.subset_adjoin F {x} (by simp)) m
  letI : Algebra (S.map e) S := (IntermediateField.inclusion hmap).toAlgebra
  have hr : IntermediateField.relfinrank (S.map e) S = m := by
    change IntermediateField.relfinrank ((IntermediateField.adjoin F {x}).map e)
      (IntermediateField.adjoin F {x}) = m
    rw [IntermediateField.adjoin_map, Set.image_singleton, he]
    exact relfinrank_adjoin_pow x hx m
  have hd : Module.finrank (S.map e) S = m :=
    (IntermediateField.relfinrank_eq_finrank_of_le hmap).symm.trans hr
  exact (NT0190FieldRangeDegree.finrank_fieldRange_eq_finrank_map e S hmap).trans hd


end NT0180Geometry

/-! Function-field infrastructure copied inline, with attribution, from the
NT0190 characteristic-p solution (NT0190CharP). The statements here hold in all
characteristics. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
namespace NT0190CharP
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
section FunctionField
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
private theorem polynomial_to_coordinateRing_injective :
    Function.Injective (algebraMap K[X] W.toAffine.CoordinateRing) := by
  intro p q hpq
  have hzero : (algebraMap K[X] W.toAffine.CoordinateRing) (p - q) = 0 := by
    simpa only [map_sub, sub_eq_zero] using hpq
  have hs : (p - q) • (1 : W.toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Y = 0 := by
    simpa [WeierstrassCurve.Affine.CoordinateRing.smul,
      WeierstrassCurve.Affine.CoordinateRing.mk,
      AdjoinRoot.mk_C] using hzero
  exact sub_eq_zero.mp (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero hs).1
private noncomputable instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
private noncomputable instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
private noncomputable instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
private noncomputable instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
private noncomputable instance : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
private theorem polynomial_to_functionField_injective :
    Function.Injective (algebraMap K[X] W.toAffine.FunctionField) :=
  FaithfulSMul.algebraMap_injective K[X] _
theorem transcendental_generic_x :
    Transcendental K ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) := by
  rw [transcendental_iff_injective]
  intro p q hpq
  have hcomp : ∀ p : K[X],
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) p =
      (algebraMap K[X] W.toAffine.FunctionField) p := by
    intro p
    rw [← RatFunc.algebraMap_X]
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
    rw [Polynomial.aeval_def]
    let f : K[X] →+* W.toAffine.FunctionField :=
      Polynomial.eval₂RingHom (algebraMap K W.toAffine.FunctionField)
        ((algebraMap K[X] W.toAffine.FunctionField) X)
    have hf : f = algebraMap K[X] W.toAffine.FunctionField := by
      apply Polynomial.ringHom_ext
      · intro a
        dsimp [f]
        rw [Polynomial.eval₂_C]
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) ((algebraMap K K[X]) a)
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) (C a)
        rfl
      · simp [f]
    exact congrArg (fun g : K[X] →+* W.toAffine.FunctionField => g p) hf
  exact polynomial_to_functionField_injective W (by
    rw [← hcomp p, ← hcomp q]
    exact hpq)
theorem function_field_quadratic :
    letI : Algebra (RatFunc K) W.toAffine.FunctionField :=
      RatFunc.liftAlgebra K W.toAffine.FunctionField
    Module.finrank (RatFunc K) W.toAffine.FunctionField = 2 := by
  have hfin : Module.finrank K[X] W.toAffine.CoordinateRing = 2 := by
    simpa using Module.finrank_eq_card_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  haveI : Module.Finite K[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  haveI : Algebra.IsAlgebraic K[X] W.toAffine.CoordinateRing :=
    Algebra.IsAlgebraic.of_finite K[X] W.toAffine.CoordinateRing
  letI : Module.Free K[X] W.toAffine.CoordinateRing :=
    Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  letI : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
    Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
  haveI : FaithfulSMul K[X] W.toAffine.FunctionField :=
    FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
  letI : Algebra (RatFunc K) W.toAffine.FunctionField :=
    RatFunc.liftAlgebra K W.toAffine.FunctionField
  letI : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
    RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
  have h := Algebra.IsAlgebraic.finrank_of_isFractionRing
    K[X] (RatFunc K) W.toAffine.CoordinateRing W.toAffine.FunctionField
  exact h.trans hfin
/-- The function field is finite (degree 2) over the rational x-line. -/
theorem finiteDimensional_adjoin_generic_x :
    FiniteDimensional ↥(IntermediateField.adjoin K
      {(algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X})
      W.toAffine.FunctionField := by
  classical
  set xb : W.toAffine.FunctionField :=
    (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X with hxb
  have htrans : Transcendental K xb := transcendental_generic_x W
  have h2 : Module.finrank (RatFunc K) W.toAffine.FunctionField = 2 :=
    function_field_quadratic W
  have hae : ∀ p : K[X], Polynomial.aeval xb p =
      (algebraMap K[X] W.toAffine.FunctionField) p := by
    intro p
    rw [hxb, ← RatFunc.algebraMap_X]
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
    rw [Polynomial.aeval_def]
    let f : K[X] →+* W.toAffine.FunctionField :=
      Polynomial.eval₂RingHom (algebraMap K W.toAffine.FunctionField)
        ((algebraMap K[X] W.toAffine.FunctionField) X)
    have hfx : f = algebraMap K[X] W.toAffine.FunctionField := by
      apply Polynomial.ringHom_ext
      · intro a
        dsimp [f]
        rw [Polynomial.eval₂_C]
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) ((algebraMap K K[X]) a)
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) (C a)
        rfl
      · simp [f]
    exact congrArg (fun g : K[X] →+* W.toAffine.FunctionField => g p) hfx
  have hc : ∀ r : RatFunc K,
      ((RatFunc.algEquivOfTranscendental xb htrans r :
          ↥(IntermediateField.adjoin K {xb})) : W.toAffine.FunctionField) =
      (algebraMap (RatFunc K) W.toAffine.FunctionField) r := by
    intro r
    have hLHS : ((RatFunc.algEquivOfTranscendental xb htrans r :
          ↥(IntermediateField.adjoin K {xb})) : W.toAffine.FunctionField) =
        Polynomial.aeval xb r.num / Polynomial.aeval xb r.denom := by
      simpa using RatFunc.algEquivOfTranscendental_apply xb htrans r
    rw [hLHS, hae, hae]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
  have hc' : (algebraMap ↥(IntermediateField.adjoin K {xb})
        W.toAffine.FunctionField).comp
        (RatFunc.algEquivOfTranscendental xb htrans).toRingEquiv.toRingHom =
      (RingEquiv.refl W.toAffine.FunctionField).toRingHom.comp
        (algebraMap (RatFunc K) W.toAffine.FunctionField) := by
    apply RingHom.ext
    intro r
    simpa using hc r
  have hfin : Module.finrank (RatFunc K) W.toAffine.FunctionField =
      Module.finrank ↥(IntermediateField.adjoin K {xb}) W.toAffine.FunctionField :=
    Algebra.finrank_eq_of_equiv_equiv
      (RatFunc.algEquivOfTranscendental xb htrans).toRingEquiv (RingEquiv.refl _) hc'
  rw [h2] at hfin
  exact Module.finite_of_finrank_pos (by rw [← hfin]; norm_num)


/-- Over a finite coefficient field the genuine q-power pullback has image
extension of degree q on the elliptic-curve function field. -/
theorem frobenius_function_field_degree [Fintype K] :
    Module.finrank (FiniteField.frobeniusAlgHom K W.toAffine.FunctionField).fieldRange
      W.toAffine.FunctionField = Fintype.card K := by
  letI := finiteDimensional_adjoin_generic_x W
  apply NT0180Geometry.finrank_fieldRange_of_power
    (FiniteField.frobeniusAlgHom K W.toAffine.FunctionField)
    ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
    (transcendental_generic_x W) (Fintype.card K)
  exact FiniteField.frobeniusAlgHom_apply K _ _

end FunctionField
end NT0190CharP

namespace NT0180Geometry
open WeierstrassCurve WeierstrassCurve.Affine Polynomial LeanNTBench.EllipticCurve
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable def genericX : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (CoordinateRing.mk W.toAffine (C X))
noncomputable def genericY : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (CoordinateRing.mk W.toAffine X)

/-- The canonical generic point satisfies the actual Weierstrass equation.
Proof adapted inline from NT0190CharP.genericXY_equation. -/
theorem genericXY_equation :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (genericX W) (genericY W) := by
  have hh :
      (Polynomial.evalEvalRingHom (genericX W) (genericY W)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F W.toAffine.FunctionField))) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
        (CoordinateRing.mk W.toAffine) := by
    ext <;> simp [genericX, genericY, AdjoinRoot.mk_C]
    rfl
  rw [WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.map_polynomial]
  change ((Polynomial.evalEvalRingHom (genericX W) (genericY W)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F W.toAffine.FunctionField))))
      W.toAffine.polynomial = 0
  rw [hh, RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]

lemma rationalCoordinates_frobenius :
    rationalCoordinatesOfForms W (frobeniusForms (F := F)) =
      (genericX W ^ Fintype.card F, genericY W ^ Fintype.card F) := by
  simp [rationalCoordinatesOfForms, frobeniusForms, dehomogenize, genericX, genericY]

lemma generic_frobenius_equation :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation
      (genericX W ^ Fintype.card F) (genericY W ^ Fintype.card F) := by
  let e := FiniteField.frobeniusAlgHom F W.toAffine.FunctionField
  have hw : (W.baseChange W.toAffine.FunctionField).map e.toRingHom =
      W.baseChange W.toAffine.FunctionField := by
    ext <;> exact e.commutes _
  have h := (genericXY_equation W).map e.toRingHom
  rw [hw] at h
  exact h

lemma coordinateRingPullback_frobenius :
    coordinateRingPullback W W (genericX W ^ Fintype.card F)
      (genericY W ^ Fintype.card F) (generic_frobenius_equation W) =
    (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField).toRingHom.comp
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) := by
  unfold coordinateRingPullback
  apply AdjoinRoot.ringHom_ext
  · rw [AdjoinRoot.lift_comp_of]
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change (algebraMap F W.toAffine.FunctionField) c =
        (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField)
          ((algebraMap F W.toAffine.FunctionField) c)
      exact ((FiniteField.frobeniusAlgHom F W.toAffine.FunctionField).commutes c).symm
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change genericX W ^ Fintype.card F =
        (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField) (genericX W)
      rfl
  · rw [AdjoinRoot.lift_root]
    rfl

lemma generic_frobenius_injective : Function.Injective
    (coordinateRingPullback W W (genericX W ^ Fintype.card F)
      (genericY W ^ Fintype.card F) (generic_frobenius_equation W)) := by
  rw [coordinateRingPullback_frobenius]
  exact (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField).injective.comp
    (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)

lemma functionFieldPullback_frobenius :
    functionFieldPullback W W (genericX W ^ Fintype.card F)
      (genericY W ^ Fintype.card F) (generic_frobenius_equation W)
      (generic_frobenius_injective W) =
    (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField).toRingHom := by
  unfold functionFieldPullback
  apply IsFractionRing.lift_unique
  intro x
  exact congrArg (fun f : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField => f x)
    (coordinateRingPullback_frobenius W).symm

/-- Transport from the image-subfield degree to the extension defined by the
embedding itself. No finiteness assumption is used for the transport. -/
lemma finrank_twisted_eq_range {A L : Type*} [Field A] [Field L] [Algebra A L]
    (e : L →ₐ[A] L) :
    (letI : Algebra L L := e.toRingHom.toAlgebra
     Module.finrank L L) = Module.finrank e.fieldRange L := by
  let imageModule : Module e.fieldRange L := inferInstance
  letI : Algebra L L := e.toRingHom.toAlgebra
  letI : Module L L := Algebra.toModule
  letI : Module e.fieldRange L := imageModule
  let i : L ≃+* e.fieldRange := (AlgEquiv.ofInjectiveField e).toRingEquiv
  have hr : Module.rank L L = Module.rank e.fieldRange L := by
    refine rank_eq_of_equiv_equiv (fun r => i r) (AddEquiv.refl L)
      (EquivLike.bijective i) ?_
    intro r x
    change e r * x = (i r : L) * x
    rfl
  exact congrArg Cardinal.toNat hr

lemma generic_frobenius_finite : FunctionFieldFinite W W
    (genericX W ^ Fintype.card F) (genericY W ^ Fintype.card F)
    (generic_frobenius_equation W) (generic_frobenius_injective W) := by
  unfold FunctionFieldFinite
  rw [functionFieldPullback_frobenius]
  letI : Algebra W.toAffine.FunctionField W.toAffine.FunctionField :=
    (FiniteField.frobeniusAlgHom F W.toAffine.FunctionField).toRingHom.toAlgebra
  letI : Module W.toAffine.FunctionField W.toAffine.FunctionField := Algebra.toModule
  apply Module.finite_of_finrank_pos
  rw [finrank_twisted_eq_range, NT0190CharP.frobenius_function_field_degree]
  exact Fintype.card_pos

lemma generic_frobenius_degree : functionFieldDegree W W
    (genericX W ^ Fintype.card F) (genericY W ^ Fintype.card F)
    (generic_frobenius_equation W) (generic_frobenius_injective W)
    (generic_frobenius_finite W) = Fintype.card F := by
  unfold functionFieldDegree
  rw [functionFieldPullback_frobenius]
  exact (finrank_twisted_eq_range _).trans
    (NT0190CharP.frobenius_function_field_degree W)

end NT0180Geometry

namespace NT0180Geometry
open WeierstrassCurve LeanNTBench.EllipticCurve
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) [W.IsElliptic]

/-- Actual degree data for the regular projective Frobenius, tied to its global
coordinate forms rather than an abstractly supplied degree value. -/
noncomputable def frobeniusDegreeData :
    CurveMorphismDegreeData W W (frobeniusRegular (K := K) W) where
  genericOpenForm := 1
  genericOpenDegree := 0
  genericOpenHomogeneous := MvPolynomial.isHomogeneous_one (Fin 3) F
  genericForms := frobeniusForms
  genericFormDegree := Fintype.card F
  genericFormsHomogeneous := frobeniusForms_homogeneous
  genericOpenNonempty := ⟨0, by simp⟩
  genericAgreement Q _ := by
    rw [← coordinates_frobenius]
    exact ⟨coordinates_nonsingular W _, fromAffine_coordinates W _⟩
  genericDenominatorNonzero := by simp [dehomogenize, frobeniusForms]
  genericEquation := by
    rw [rationalCoordinates_frobenius]
    exact generic_frobenius_equation W
  genericInjective := by
    simpa only [rationalCoordinates_frobenius] using generic_frobenius_injective W
  genericFinite := by
    simpa only [rationalCoordinates_frobenius] using generic_frobenius_finite W

lemma frobeniusDegreeData_degree :
    (frobeniusDegreeData (K := K) W).degree = Fintype.card F := by
  unfold CurveMorphismDegreeData.degree
  simpa only [frobeniusDegreeData, rationalCoordinates_frobenius] using
    generic_frobenius_degree W

end NT0180Geometry

namespace NT0190CharP
open WeierstrassCurve
open scoped IntermediateField
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic]

lemma iterated_frobenius_apply (n : ℕ) (z : W.toAffine.FunctionField) :
    ((FiniteField.frobeniusAlgHom K W.toAffine.FunctionField) ^ n) z =
      z ^ (Fintype.card K ^ n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgHom.mul_apply, ih, FiniteField.frobeniusAlgHom_apply,
      ← pow_mul, Nat.pow_succ, Nat.mul_comm]

/-- The function-field degree is q^n for every actual Frobenius iterate. -/
theorem iterated_frobenius_function_field_degree (n : ℕ) :
    Module.finrank ((FiniteField.frobeniusAlgHom K W.toAffine.FunctionField) ^ n).fieldRange
      W.toAffine.FunctionField = Fintype.card K ^ n := by
  letI := finiteDimensional_adjoin_generic_x W
  apply NT0180Geometry.finrank_fieldRange_of_power
    ((FiniteField.frobeniusAlgHom K W.toAffine.FunctionField) ^ n)
    ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
    (transcendental_generic_x W) (Fintype.card K ^ n)
  exact iterated_frobenius_apply W n _

end NT0190CharP

end

/-! Inlined proof component: NT0180Negation. -/
section

/-! NT0180: the genuine negation involution on the elliptic function field.
Temporary dependency on the freshly built NT0180 checkpoint; the final
standalone checkpoint will inline it. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

namespace NT0180Negation
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate Classical
noncomputable section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

abbrev CR := W.toAffine.CoordinateRing
abbrev FF := W.toAffine.FunctionField

def crX : CR W := CoordinateRing.mk W.toAffine (C X)
def crY : CR W := CoordinateRing.mk W.toAffine X

lemma cr_equation : (W.baseChange (CR W)).toAffine.Equation (crX W) (crY W) := by
  have hh :
      (Polynomial.evalEvalRingHom (crX W) (crY W)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F (CR W)))) =
        CoordinateRing.mk W.toAffine := by
    ext <;> simp [crX, crY, AdjoinRoot.mk_C]
    rfl
  rw [WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.map_polynomial]
  change ((Polynomial.evalEvalRingHom (crX W) (crY W)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F (CR W)))))
      W.toAffine.polynomial = 0
  rw [hh, AdjoinRoot.mk_self]

def negCR : CR W →+* CR W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap F (CR W)) (crX W))
    ((W.baseChange (CR W)).toAffine.negY (crX W) (crY W)) (by
      have hh := ((W.baseChange (CR W)).toAffine.equation_neg (crX W) (crY W)).mpr
        (cr_equation W)
      rw [WeierstrassCurve.Affine.Equation] at hh
      simpa [Polynomial.eval₂_eval₂RingHom_apply,
        WeierstrassCurve.Affine.map_polynomial] using hh)

@[simp] lemma negCR_C (c : F) : negCR W (algebraMap F (CR W) c) =
    algebraMap F (CR W) c := by
  change negCR W (CoordinateRing.mk W.toAffine (C (C c))) = _
  simp [negCR]

@[simp] lemma negCR_x : negCR W (crX W) = crX W := by
  simp [negCR, crX]

@[simp] lemma negCR_y : negCR W (crY W) =
    -(crY W) - algebraMap F (CR W) W.a₁ * crX W - algebraMap F (CR W) W.a₃ := by
  simp [negCR, crY, Affine.negY]

lemma negCR_involutive : Function.Involutive (negCR W) := by
  have hcomp : (negCR W).comp (negCR W) = RingHom.id (CR W) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change negCR W (negCR W (algebraMap F (CR W) c)) = algebraMap F (CR W) c
        simp
      · change negCR W (negCR W (crX W)) = crX W
        simp
    · change negCR W (negCR W (crY W)) = crY W
      simp only [negCR_y, map_sub, map_neg, map_mul, negCR_C, negCR_x]
      ring
  intro a
  exact congrArg (fun e : CR W →+* CR W => e a) hcomp

def negFF : FF W →+* FF W :=
  IsFractionRing.lift (g := (algebraMap (CR W) (FF W)).comp (negCR W)) (by
    intro a b h
    exact (negCR_involutive W).injective (IsFractionRing.injective (CR W) (FF W) h))

@[simp] lemma negFF_algebraMap (z : CR W) :
    negFF W (algebraMap (CR W) (FF W) z) =
      algebraMap (CR W) (FF W) (negCR W z) :=
  IsFractionRing.lift_algebraMap _ z

lemma negFF_involutive : Function.Involutive (negFF W) := by
  have hcomp : (negFF W).comp (negFF W) = RingHom.id (FF W) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (CR W))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, negFF_algebraMap, RingHom.id_apply]
    rw [negCR_involutive W x]
  intro a
  exact congrArg (fun e : FF W →+* FF W => e a) hcomp

@[simp] lemma negFF_C (c : F) :
    negFF W (algebraMap F (FF W) c) = algebraMap F (FF W) c := by
  rw [IsScalarTower.algebraMap_apply F (CR W) (FF W), negFF_algebraMap, negCR_C]

@[simp] lemma negFF_x : negFF W (NT0180Geometry.genericX W) = NT0180Geometry.genericX W := by
  change negFF W (algebraMap (CR W) (FF W) (crX W)) = _
  rw [negFF_algebraMap, negCR_x]
  rfl

@[simp] lemma negFF_y : negFF W (NT0180Geometry.genericY W) =
    -(NT0180Geometry.genericY W) - algebraMap F (FF W) W.a₁ * NT0180Geometry.genericX W -
      algebraMap F (FF W) W.a₃ := by
  change negFF W (algebraMap (CR W) (FF W) (crY W)) = _
  rw [negFF_algebraMap, negCR_y]
  simp [map_sub, map_neg, map_mul, ← IsScalarTower.algebraMap_apply F (CR W) (FF W),
    crX, crY, NT0180Geometry.genericX, NT0180Geometry.genericY]

def negAlg : FF W →ₐ[F] FF W := { negFF W with commutes' := negFF_C W }

def negEquiv : FF W ≃ₐ[F] FF W :=
  AlgEquiv.ofBijective (negAlg W) (negFF_involutive W).bijective


lemma negCR_y_ne : negCR W (crY W) ≠ crY W := by
  intro h
  have hz : (C W.a₁ * X + C W.a₃) • (1 : CR W) + (C (2 : F)) • crY W = 0 := by
    rw [negCR_y] at h
    simp only [CoordinateRing.smul, map_add, map_mul, map_ofNat, mul_one]
    change ((algebraMap F (CR W) W.a₁) * crX W + algebraMap F (CR W) W.a₃) +
      2 * crY W = 0
    linear_combination -h
  obtain ⟨hcoef,h2⟩ := CoordinateRing.smul_basis_eq_zero hz
  have htwo : (2 : F) = 0 := Polynomial.C_injective (by simpa using h2)
  have ha1 : W.a₁ = 0 := by
    simpa using congrArg (fun p : F[X] => p.coeff 1) hcoef
  have ha3 : W.a₃ = 0 := by
    simpa using congrArg (fun p : F[X] => p.coeff 0) hcoef
  have hfour : (4 : F) = 0 := by linear_combination 2 * htwo
  have hd : W.Δ = 0 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha3, htwo, hfour]
  exact W.Δ'.ne_zero (W.coe_Δ'.trans hd)

lemma negFF_y_ne : negFF W (NT0180Geometry.genericY W) ≠ NT0180Geometry.genericY W := by
  intro h
  apply negCR_y_ne W
  apply IsFractionRing.injective (CR W) (FF W)
  exact (negFF_algebraMap W (crY W)).symm.trans h

private instance : Module.Free F[X] (CR W) := Module.Free.of_basis (CoordinateRing.basis W.toAffine)
private instance : FaithfulSMul F[X] (CR W) := Module.Free.instFaithfulSMulOfNontrivial F[X] (CR W)
private instance : FaithfulSMul F[X] (FF W) := FractionRing.instFaithfulSMul F[X] (CR W)
noncomputable instance ratFuncAlgebra : Algebra (RatFunc F) (FF W) := RatFunc.liftAlgebra F (FF W)
instance ratFuncTower : IsScalarTower F[X] (RatFunc F) (FF W) :=
  RatFunc.isScalarTower_liftAlgebra F (FF W)

lemma negCR_polynomial (p : F[X]) :
    negCR W (algebraMap F[X] (CR W) p) = algebraMap F[X] (CR W) p := by
  have h : (negCR W).comp (algebraMap F[X] (CR W)) = algebraMap F[X] (CR W) := by
    apply Polynomial.ringHom_ext
    · intro c
      change negCR W (algebraMap F (CR W) c) = _
      exact negCR_C W c
    · exact negCR_x W
  exact congrArg (fun f : F[X] →+* CR W => f p) h

lemma negFF_polynomial (p : F[X]) :
    negFF W (algebraMap F[X] (FF W) p) = algebraMap F[X] (FF W) p := by
  rw [IsScalarTower.algebraMap_apply F[X] (CR W) (FF W), negFF_algebraMap, negCR_polynomial]

lemma negFF_ratFunc (r : RatFunc F) :
    negFF W (algebraMap (RatFunc F) (FF W) r) = algebraMap (RatFunc F) (FF W) r := by
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
    negFF_polynomial, negFF_polynomial]

def negFixed : IntermediateField (RatFunc F) (FF W) :=
  (RingHom.eqLocusField (negFF W) (RingHom.id (FF W))).toIntermediateField
    (negFF_ratFunc W)

lemma negFixed_eq_bot : negFixed W = ⊥ := by
  have hfin : Module.finrank (RatFunc F) (FF W) = 2 := NT0190CharP.function_field_quadratic W
  letI : FiniteDimensional (RatFunc F) (FF W) :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  letI := IntermediateField.isSimpleOrder_of_finrank_prime (RatFunc F) (FF W)
    (hfin ▸ Nat.prime_two)
  rcases eq_bot_or_eq_top (negFixed W) with h | h
  · exact h
  · have hy : NT0180Geometry.genericY W ∈ negFixed W := h ▸ IntermediateField.mem_top
    exact False.elim (negFF_y_ne W hy)

/-- The fixed elements of genuine curve negation are exactly rational functions
of the x-coordinate, including characteristic 2. -/
theorem negFF_fixed_iff (z : FF W) :
    negFF W z = z ↔ ∃ r : RatFunc F, algebraMap (RatFunc F) (FF W) r = z := by
  change z ∈ negFixed W ↔ _
  rw [negFixed_eq_bot]
  exact IntermediateField.mem_bot

end
end NT0180Negation

end

/-! Inlined proof component: NT0180DegreeLawBase. -/
section
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE.

The addition/subtraction polynomials, discriminant Bezout identities and point formulas
are ported from mathlib master Affine/AddSubMap.lean, Affine/Formula.lean and
Affine/Point.lean (downloaded 2026-10-24). The NT0181Degree lemmas below prove exact
polynomial degree identities over a constant base field. This is a partial NT0181
artifact, not a proof of the benchmark target.
-/

/-! Copied inline for NT0180 from NT0181DegreeLaw.lean. Michael Stoll
author attribution and the NT0181Degree namespace are retained. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 0
section
namespace WeierstrassCurve.Affine
variable {R F : Type*} [CommRing R] [Field F]
  {W' : Affine R} {W : Affine F} [DecidableEq F]
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

/-!
### Some statements about the numerator and denominator of the x-coordinate of 2*P

We add the explicit formula for the duplication map on the `x`-coordinate here
(see `WeierstrassCurve.Affine.addX_self_of_Y_ne` below)
even though this duplicates a small part of the theory of division polynomials.
In this way, we avoid importing all the division polynomial machinery.
We keep the associated API light-weight.
-/

/-- The polynomial on the left is the denominator of the rational expression for the `x`-coordinate
of twice the point `(x, y)`. This is the same as `W'.Ψ₂Sq` evaluated at `x`.
The statement corresponds to `W'.C_Ψ₂Sq` after evaluation (but note that `C_Ψ₂Sq`
is not available in this file). -/
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

/-- The denominator in the rational expression for the `x`-coordinate of twice the point `(x, y)`
vanishes if and only if the point is equal to its negative. -/
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

omit [DecidableEq F] in
/-- If `(x, y)` is a nonsingular point on `W` in affine coordinates, then the `x`-coordinate
of its double is well-defined as a point on the projective line: in the corresponding rational
expression, at least one of the numerator and denominator does not vanish. -/
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

/-- We give an explicit expression for `xRep` of `P + P` when `P ≠ 0` and `2*P = 0`. -/
lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

/-- We give an explicit expression for `xRep` of `P + Q` when `P ≠ ±Q`. -/
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

/-- We give an explicit expression for `xRep` of `P - Q` when `P ≠ ±Q`. -/
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve

/-!
### The addition-and-subtraction map on x-coordinates
-/

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

open MvPolynomial

name_poly_vars s, t, u over R

/-- The polynomial map on coordinate vectors giving
`(x(P) * x(Q) : x(P) + x(Q) : 1) ↦ (x(P+Q) * x(P-Q) : x(P+Q) + x(P-Q) : 1)`
for points `P`, `Q` on the Weierstrass curve `W`. -/
noncomputable def addSubMap : Fin 3 → MvPolynomial (Fin 3) R :=
  ![s ^ 2 - C W.b₄ * s * u - C W.b₆ * t * u - C W.b₈ * u ^ 2,
    C 2 * t * s + C W.b₂ * s * u + C W.b₄ * t * u + C W.b₆ * u ^ 2,
    t ^ 2 - C 4 * s * u]

/-- The coefficient polynomials in linear combinations of the polynomials in `addSubMap`
that result in the fourth powers of the variables, multiplied by `W.Δ`. -/
noncomputable def addSubMapCoeff : Fin 3 × Fin 3 → MvPolynomial (Fin 3) R :=
  ![![C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * s ^ 2 +
        C (2 * W.b₂ * W.b₄ * W.b₈ - 2 * W.b₄ ^ 2 * W.b₆ - 10 * W.b₆ * W.b₈) * s * t +
        C (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2) * s * u +
        C (3 * W.b₄ ^ 2 * W.b₈ - 3 * W.b₄ * W.b₆ ^ 2) * t ^ 2 +
        C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t * u,
      C (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) * s ^ 2 +
        C (2 * W.b₂ * W.b₆ * W.b₈ - 2 * W.b₄ * W.b₆ ^ 2 - 10 * W.b₈ ^ 2) * s * t +
        C (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈) * s * u +
        C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t ^ 2 +
        C (3 * W.b₄ * W.b₈ ^ 2 - 3 * W.b₆ ^ 2 * W.b₈) * t * u,
      C (W.b₂ * W.b₆ * W.b₈ - 8 * W.b₄ ^ 2 * W.b₈ + 7 * W.b₄ * W.b₆ ^ 2) * s ^ 2 +
        C (-6 * W.b₄ * W.b₆ * W.b₈ + 6 * W.b₆ ^ 3) * s * t +
        C (-8 * W.b₄ * W.b₈ ^ 2 + 8 * W.b₆ ^ 2 * W.b₈) * s * u],
    ![C (96 * W.b₆) * s * t + C (12 * W.b₂ * W.b₆ - 64 * W.b₈) * t ^ 2 +
        C (16 * W.b₄ * W.b₆) * t * u,
      C (-48 * W.b₆) * s ^ 2 + C (32 * W.b₈) * s * t +
        C (-4 * W.b₂ * W.b₈ + 16 * W.b₄ * W.b₆) * t ^ 2 + C (16 * W.b₄ * W.b₈) * t * u,
      C (-12 * W.b₂ * W.b₆) * s ^ 2 + C (8 * W.b₂ * W.b₈ - 32 * W.b₄ * W.b₆) * s * t +
        C (-12 * W.b₆ ^ 2) * s * u +
        C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * t ^ 2 +
        C (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₂ * W.b₆ ^ 2) * t * u],
    ![C (-12) * t ^ 2 + C (-4 * W.b₂) * t * u + C (W.b₂ ^ 2 - 32 * W.b₄) * u ^ 2,
      C 6 * s * t + C (-W.b₂) * s * u + C (-5 * W.b₄) * t * u + C (W.b₂ * W.b₄ - 27 * W.b₆) * u ^ 2,
      C (-8 * W.b₄) * s * u + C (-12 * W.b₆) * t * u + C (W.b₄ ^ 2 - 28 * W.b₈) * u ^ 2]].uncurry

private lemma CXX {i : Fin 3} {a : R} : (C a * X (R := R) i ^ 2).IsHomogeneous 2 :=
  isHomogeneous_C_mul_X_pow ..

private lemma CXY {i j : Fin 3} {a : R} : (C a * X (R := R) i * X j).IsHomogeneous 2 :=
  .mul (isHomogeneous_C_mul_X ..) (isHomogeneous_X ..)

lemma isHomogeneous_addSubMap (i : Fin 3) : (addSubMap W i).IsHomogeneous 2 := by
  simp only [addSubMap]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  · exact isHomogeneous_X_pow .. |>.sub CXY |>.sub CXY |>.sub CXX
  · exact CXY.add CXY |>.add CXY |>.add CXX
  · exact isHomogeneous_X_pow .. |>.sub CXY

lemma isHomogeneous_addSubMapCoeff (ij : Fin 3 × Fin 3) :
    (addSubMapCoeff W ij).IsHomogeneous 2 := by
  simp only [addSubMapCoeff]
  fin_cases ij <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Function.uncurry_apply_pair,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, neg_mul, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta]
    -- The following works, but is slow (44894 vs. 11717 heartbeats):
    -- <;> repeat first | refine .add ?_ CXY | refine .add ?_ CXX | exact CXX | exact CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY
  · exact CXY.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXX
  · exact CXY.add CXY |>.add CXY |>.add CXX
  · exact CXY.add CXY |>.add CXX

@[simp] lemma addSubMap_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin 3) :
    (W.map f).addSubMap i = MvPolynomial.map f (W.addSubMap i) := by
  fin_cases i <;> simp [addSubMap, map_ofNat]

@[simp] lemma addSubMapCoeff_map {S : Type*} [CommRing S] (f : R →+* S)
    (ij : Fin 3 × Fin 3) :
    (W.map f).addSubMapCoeff ij = MvPolynomial.map f (W.addSubMapCoeff ij) := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [addSubMapCoeff, map_ofNat]

variable [W.IsElliptic]

lemma addSubMapCoeff_condition (x : Fin 3 → R) (i : Fin 3) :
    ∑ j : Fin 3, (C (↑W.Δ'⁻¹ : R) * addSubMapCoeff W (i, j)).eval x *
      (addSubMap W j).eval x = x i ^ 4 := by
  simp only [eval_mul, eval_C, mul_assoc]
  rw [← Finset.mul_sum, Units.inv_mul_eq_iff_eq_mul, Fin.sum_univ_three, addSubMap, addSubMapCoeff,
    Function.uncurry_apply_pair, coe_Δ', Δ]
  fin_cases i <;> simp <;> grind only [b_relation]

lemma addSubMap_ne_zero [IsReduced R] {x : Fin 3 → R} (hx : x ≠ 0) :
    (addSubMap W · |>.eval x) ≠ 0 := by
  contrapose hx
  ext i
  simpa [congrFun hx] using (addSubMapCoeff_condition W x i).symm

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

/-- This map sends a pair `P`, `Q` of nonsingular points in affine coordinates on `W`
to a triple projectively equivalent to `![x(P) * x(Q), x(P) + x(Q), 1]`.

In more geometric terms, this is the map `Sym² W → Sym² ℙ¹ ≃ ℙ²` induced by `x : W → ℙ¹`. -/
noncomputable def sym2x (P Q : W'.Point) : Fin 3 → R :=
  letI Px := P.xRep
  letI Qx := Q.xRep
  ![Px 0 * Qx 0, Px 0 * Qx 1 + Px 1 * Qx 0, Px 1 * Qx 1]

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

@[simp]
lemma sym2x_zero_zero : (0 : W'.Point).sym2x 0 = ![1, 0, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_zero_some {x y : R} (h : W'.Nonsingular x y) :
    (0 : W'.Point).sym2x (some x y h) = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_some_zero {x y : R} (h : W'.Nonsingular x y) :
    (some x y h).sym2x 0 = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_some_some {x y x' y' : R} (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') :
    (some x y h).sym2x (some x' y' h') = ![x * x', x + x', 1] := by
  simp [sym2x]

lemma sym2x_ne_zero [Nontrivial R] (P Q : W'.Point) : P.sym2x Q ≠ 0 := by
  cases P <;> cases Q <;> simp [sym2x, xRep]

lemma sym2x_comm (P Q : W'.Point) : P.sym2x Q = Q.sym2x P := by
  cases P <;> cases Q <;> simp [← zero_def, mul_comm, add_comm]

@[simp]
lemma sym2x_neg_left (P Q : W'.Point) : (-P).sym2x Q = P.sym2x Q := by
  simp [sym2x]

@[simp]
lemma sym2x_neg_right (P Q : W'.Point) : P.sym2x (-Q) = P.sym2x Q := by
  simp [sym2x]

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

/- This lemma can be deduced easily from the more general result that follows (it is used in its
proof for the special case `P = Q`), so can be private. -/
private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    -- The following relations are needed for the `grobner` calls below.
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp <;> field_simp [sub_ne_zero_of_ne hxPQ] <;> grobner

end Field

end WeierstrassCurve.Affine.Point

end

namespace NT0181Degree

noncomputable section
open Polynomial
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

def height (x : ι → K[X]) : ℕ := Finset.univ.sup fun i => (x i).natDegree

lemma le_height (x : ι → K[X]) (i : ι) : (x i).natDegree ≤ height x :=
  Finset.le_sup (f := fun i => (x i).natDegree) (Finset.mem_univ i)

lemma eval_degree_bound {p : MvPolynomial ι K} {d H : ℕ}
    (hp : p.IsHomogeneous d) (x : ι → K[X]) (hx : ∀ i, (x i).natDegree ≤ H) :
    (MvPolynomial.eval₂ Polynomial.C x p).natDegree ≤ d * H := by
  classical
  change (∑ s ∈ p.support, Polynomial.C (p.coeff s) *
    ∏ i ∈ s.support, x i ^ s i).natDegree ≤ d * H
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  calc
    _ ≤ (Polynomial.C (p.coeff s)).natDegree +
        (∏ i ∈ s.support, x i ^ s i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i ∈ s.support, x i ^ s i).natDegree := by simp
    _ ≤ ∑ i ∈ s.support, (x i ^ s i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i * H := Finset.sum_le_sum fun i hi =>
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hx i))
    _ = d * H := by rw [← Finset.sum_mul, ← hp.degree_eq_sum_deg_support hs]

lemma eval_addSubMap_condition (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) (i : Fin 3) :
    ∑ j : Fin 3,
      (Polynomial.C (↑W.Δ'⁻¹ : K) *
        MvPolynomial.eval₂ Polynomial.C x (W.addSubMapCoeff (i,j))) *
        MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j) = x i ^ 4 := by
  have heq := (W.map Polynomial.C).addSubMapCoeff_condition x i
  simpa only [WeierstrassCurve.addSubMap_map, WeierstrassCurve.addSubMapCoeff_map,
    WeierstrassCurve.coe_inv_map_Δ', MvPolynomial.eval_mul, MvPolynomial.eval_C,
    ← MvPolynomial.eval₂_eq_eval_map] using heq

/-- The addition/subtraction morphism preserves primitive polynomial coordinates. -/
lemma primitive_eval_addSubMap (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) (hx : Ideal.span (Set.range x) = ⊤) :
    Ideal.span (Set.range (fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j))) = ⊤ := by
  classical
  let y := fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)
  let I : Ideal K[X] := Ideal.span (Set.range y)
  have hxmem (i : Fin 3) : x i ∈ I.radical := by
    refine Ideal.mem_radical_iff.mpr ⟨4, ?_⟩
    rw [← eval_addSubMap_condition W x i]
    exact I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← hx]
  exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hxmem i)

lemma height_eval_addSubMap (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) :
    height (fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)) =
      2 * height x := by
  classical
  let y := fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)
  have hy (j : Fin 3) : (y j).natDegree ≤ 2 * height x :=
    eval_degree_bound (W.isHomogeneous_addSubMap j) x (le_height x)
  have hupper : height y ≤ 2 * height x := Finset.sup_le fun i _ => hy i
  have hlower (i : Fin 3) : 4 * (x i).natDegree ≤ 2 * height x + height y := by
    have heq := eval_addSubMap_condition W x i
    have hb (j : Fin 3) :
        ((Polynomial.C (↑W.Δ'⁻¹ : K) *
          MvPolynomial.eval₂ Polynomial.C x (W.addSubMapCoeff (i,j))) * y j).natDegree ≤
            2 * height x + height y := by
      apply Polynomial.natDegree_mul_le.trans
      apply Nat.add_le_add _ (le_height y j)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (eval_degree_bound (W.isHomogeneous_addSubMapCoeff (i,j)) x (le_height x))
    have h := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => hb j)
    rw [heq] at h
    simpa only [Polynomial.natDegree_pow] using h
  have : 4 * height x ≤ 2 * height x + height y := by
    unfold height
    rw [Finset.mul_sup₀]
    exact Finset.sup_le fun i _ => hlower i
  dsimp only [y] at hupper this
  omega


/-- Symmetric product coordinates on a pair of projective lines. -/
def symPair {R : Type*} [CommRing R] (x y : Fin 2 → R) : Fin 3 → R :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1]

lemma symPair_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {x y : Fin 2 → R} (hx : x ≠ 0) (hy : y ≠ 0) : symPair x y ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [symPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.empty_val', Fin.isValue, Pi.zero_apply] at h0 h1 h2
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro hx1
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1]
    have hy1 : y 1 = 0 := (mul_eq_zero.mp h2).resolve_left hx1
    have hy0 : y 0 = 0 := by simpa [hx0, hx1] using h1
    apply hy
    ext i
    fin_cases i <;> simp [hy0, hy1]
  · have hy0 : y 0 = 0 := (mul_eq_zero.mp h0).resolve_left hx0
    have hy1 : y 1 = 0 := by simpa [hy0, hx0] using h1
    apply hy
    ext i
    fin_cases i <;> simp [hy0, hy1]

lemma topCoeff_ne_zero [Nonempty ι] (x : ι → K[X]) (hx : x ≠ 0) :
    (fun i => (x i).coeff (height x)) ≠ 0 := by
  classical
  have hnz : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natDegree)
  by_cases hH : height x = 0
  · obtain ⟨j, hj⟩ := hnz
    have hd : (x j).natDegree = 0 := Nat.eq_zero_of_le_zero (hH ▸ le_height x j)
    intro h
    have hc : (x j).coeff 0 = 0 := by simpa [hH] using congrFun h j
    exact hj (Polynomial.leadingCoeff_eq_zero.mp (by simpa [← Polynomial.coeff_natDegree, hd] using hc))
  · have hxi : x i ≠ 0 := by
      intro hxi
      apply hH
      simpa [height, hxi] using heq
    intro h
    have hc : (x i).coeff (x i).natDegree = 0 := by
      simpa only [← heq] using congrFun h i
    exact hxi (Polynomial.leadingCoeff_eq_zero.mp (by simpa only [Polynomial.coeff_natDegree] using hc))

lemma height_symPair (x y : Fin 2 → K[X]) (hx : x ≠ 0) (hy : y ≠ 0) :
    height (symPair x y) = height x + height y := by
  classical
  have hbound (i : Fin 3) : (symPair x y i).natDegree ≤ height x + height y := by
    fin_cases i
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 0) (le_height y 0))
    · exact Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 0) (le_height y 1)))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 1) (le_height y 0)))
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 1) (le_height y 1))
  apply le_antisymm (Finset.sup_le fun i _ => hbound i)
  by_contra! hlt
  have hzero : symPair (fun i => (x i).coeff (height x))
      (fun i => (y i).coeff (height y)) = 0 := by
    ext i
    have hc : (symPair x y i).coeff (height x + height y) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((le_height (symPair x y) i).trans_lt hlt)
    fin_cases i <;>
      simpa [symPair, Polynomial.coeff_add,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (le_height x _) (le_height y _)] using hc
  exact symPair_ne_zero (topCoeff_ne_zero x hx) (topCoeff_ne_zero y hy) hzero


lemma primitive_symPair (x y : Fin 2 → K[X])
    (hx : IsCoprime (x 0) (x 1)) (hy : IsCoprime (y 0) (y 1)) :
    Ideal.span (Set.range (symPair x y)) = ⊤ := by
  let I : Ideal K[X] := Ideal.span (Set.range (symPair x y))
  have hac : x 0 * y 0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hsum : x 0 * y 1 + x 1 * y 0 ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hbd : x 1 * y 1 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have had : x 0 * y 1 ∈ I.radical := by
    apply Ideal.mem_radical_iff.mpr
    refine ⟨2, ?_⟩
    have hm := I.sub_mem (I.mul_mem_left (x 0 * y 1) hsum)
      (I.mul_mem_left (x 1 * y 1) hac)
    convert hm using 1 <;> ring
  have hbc : x 1 * y 0 ∈ I.radical := by
    apply Ideal.mem_radical_iff.mpr
    refine ⟨2, ?_⟩
    have hm := I.sub_mem (I.mul_mem_left (x 1 * y 0) hsum)
      (I.mul_mem_left (x 1 * y 1) hac)
    convert hm using 1 <;> ring
  apply Ideal.radical_eq_top.mp
  apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨a,b,hab⟩ := hx
  obtain ⟨c,d,hcd⟩ := hy
  have hm := I.radical.add_mem
    (I.radical.add_mem
      (I.radical.mul_mem_left (a*c) (Ideal.le_radical hac))
      (I.radical.mul_mem_left (a*d) had))
    (I.radical.add_mem
      (I.radical.mul_mem_left (b*c) hbc)
      (I.radical.mul_mem_left (b*d) (Ideal.le_radical hbd)))
  have heq : a*c*(x 0*y 0) + a*d*(x 0*y 1) +
      (b*c*(x 1*y 0) + b*d*(x 1*y 1)) = 1 := by
    calc
      _ = (a*x 0+b*x 1)*(c*y 0+d*y 1) := by ring
      _ = 1 := by rw [hab,hcd,mul_one]
  exact heq ▸ hm

lemma primitive_scale_in_range {L : Type*} [Field L] (f : K[X] →+* L)
    (hf : Function.Injective f) {x y : ι → K[X]}
    (hy : Ideal.span (Set.range y) = ⊤) {t : L}
    (hxy : ∀ i, f (x i) = t * f (y i)) :
    ∃ u : K[X], f u = t ∧ ∀ i, x i = u * y i := by
  classical
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : K[X]) ∈ Ideal.span (Set.range y) by rw [hy]; trivial)
  let u := ∑ i, a i * x i
  have hu : f u = t := by
    simp only [u, map_sum, map_mul, hxy]
    calc
      _ = t * ∑ i, f (a i) * f (y i) := by rw [Finset.mul_sum]; congr 1; funext i; ring
      _ = t := by simpa only [map_sum, map_mul, map_one, mul_one] using congrArg (fun z => t * f z) ha
  refine ⟨u,hu,fun i => hf ?_⟩
  rw [map_mul,hu,hxy]

lemma height_eq_of_primitive_scale {L : Type*} [Field L] (f : K[X] →+* L)
    (hf : Function.Injective f) {x y : ι → K[X]}
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    {t : L} (ht : t ≠ 0) (hxy : ∀ i, f (x i) = t * f (y i)) :
    height x = height y := by
  obtain ⟨u,hu,hux⟩ := primitive_scale_in_range f hf hy hxy
  obtain ⟨v,hv,hvy⟩ := primitive_scale_in_range f hf (x := y) (y := x) hx
    (t := t⁻¹) (fun i => by rw [hxy,← mul_assoc,inv_mul_cancel₀ ht,one_mul])
  unfold height
  congr 1
  funext i
  apply Polynomial.natDegree_eq_of_degree_eq
  apply Polynomial.degree_eq_degree_of_associated
  apply associated_of_dvd_dvd
  · exact ⟨v, by simpa only [mul_comm] using hvy i⟩
  · exact ⟨u, by simpa only [mul_comm] using hux i⟩


lemma pair_ne_zero_of_coprime (x : Fin 2 → K[X]) (hx : IsCoprime (x 0) (x 1)) :
    x ≠ 0 := by
  intro h
  have hx0 := congrFun h 0
  have hx1 := congrFun h 1
  simp only [Pi.zero_apply] at hx0 hx1
  obtain ⟨u,v,h⟩ := hx
  simp [hx0,hx1] at h

lemma eval_addSubMap_scale {L : Type*} [Field L] (W : WeierstrassCurve K)
    (f : K →+* L) (x : Fin 3 → L) (t : L) (i : Fin 3) :
    MvPolynomial.eval₂ f (fun j => t * x j) (W.addSubMap i) =
      t^2 * MvPolynomial.eval₂ f x (W.addSubMap i) := by
  fin_cases i <;> simp [WeierstrassCurve.addSubMap] <;> ring

lemma map_symPair_reps {L : Type*} [Field L] (f : K[X] →+* L)
    {x y : Fin 2 → K[X]} {u v : Fin 2 → L} {r s : L}
    (hx : ∀ i, f (x i) = r * u i) (hy : ∀ i, f (y i) = s * v i) (i : Fin 3) :
    f (symPair x y i) = (r*s) * symPair u v i := by
  fin_cases i <;> simp [symPair,map_mul,map_add,hx,hy] <;> ring

/-- Exact degree parallelogram law for genuine elliptic points whose four x-coordinate
images are given by primitive polynomial pairs. The field `L` may be the elliptic
function field, so this does not require a nonconstant map from P1 to the curve. -/
theorem x_degree_parallelogram {L : Type*} [Field L] [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (f : K[X] →+* L) (hf : Function.Injective f)
    (P Q : (W.map (f.comp Polynomial.C)).toAffine.Point)
    (xp xq xr xs : Fin 2 → K[X])
    (hxp : IsCoprime (xp 0) (xp 1)) (hxq : IsCoprime (xq 0) (xq 1))
    (hxr : IsCoprime (xr 0) (xr 1)) (hxs : IsCoprime (xs 0) (xs 1))
    (rp rq rr rs : L) (hrp : rp ≠ 0) (hrq : rq ≠ 0) (hrr : rr ≠ 0) (hrs : rs ≠ 0)
    (hp : ∀ i, f (xp i) = rp * P.xRep i)
    (hq : ∀ i, f (xq i) = rq * Q.xRep i)
    (hr : ∀ i, f (xr i) = rr * (P+Q).xRep i)
    (hs : ∀ i, f (xs i) = rs * (P-Q).xRep i) :
    height xr + height xs = 2 * height xp + 2 * height xq := by
  classical
  obtain ⟨t,ht,hteq⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  let out := fun i => MvPolynomial.eval₂ Polynomial.C (symPair xp xq) (W.addSubMap i)
  have hpair (i : Fin 3) : f (symPair xp xq i) = (rp*rq) * P.sym2x Q i :=
    map_symPair_reps f hp hq i
  have hrs_pair (i : Fin 3) : f (symPair xr xs i) = (rr*rs) * (P+Q).sym2x (P-Q) i :=
    map_symPair_reps f hr hs i
  have hout (i : Fin 3) :
      f (out i) = (rp*rq)^2 * t * (P+Q).sym2x (P-Q) i := by
    change f (MvPolynomial.eval₂ Polynomial.C (symPair xp xq) (W.addSubMap i)) = _
    rw [MvPolynomial.eval₂_comp_left]
    change MvPolynomial.eval₂ (f.comp Polynomial.C)
      (fun j => f (symPair xp xq j)) (W.addSubMap i) = _
    simp_rw [hpair]
    rw [eval_addSubMap_scale, MvPolynomial.eval₂_eq_eval_map,
      ← WeierstrassCurve.addSubMap_map]
    have hi := congrFun hteq i
    simp only [Pi.smul_apply,smul_eq_mul] at hi
    rw [← hi]
    ring
  have hscale : (rp*rq)^2 * t / (rr*rs) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hrp hrq)) ht)
      (mul_ne_zero hrr hrs)
  have hheight := height_eq_of_primitive_scale f hf
    (primitive_eval_addSubMap W (symPair xp xq) (primitive_symPair xp xq hxp hxq))
    (primitive_symPair xr xs hxr hxs) hscale
    (fun i => show f (out i) = ((rp*rq)^2*t/(rr*rs))*f (symPair xr xs i) by
      rw [hout,hrs_pair]
      field_simp [hrr,hrs])
  change height out = height (symPair xr xs) at hheight
  dsimp only [out] at hheight
  rw [height_eval_addSubMap,
    height_symPair xp xq (pair_ne_zero_of_coprime xp hxp) (pair_ne_zero_of_coprime xq hxq),
    height_symPair xr xs (pair_ne_zero_of_coprime xr hxr) (pair_ne_zero_of_coprime xs hxs)] at hheight
  omega

end
end NT0181Degree

end

/-! Inlined proof component: NT0180GenericHeight. -/
section

/-! NT0180 generic-point height: primitive rational x-coordinate representatives
and a genuine degree parallelogram law. The NT0181 degree-law proofs are used
through a freshly compiled, attributed copy; the final checkpoint inlines all
proof dependencies. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GenericHeight
open WeierstrassCurve WeierstrassCurve.Affine Polynomial NT0180Negation
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]

local instance : DecidableEq (FF W) := Classical.decEq _

instance : IsScalarTower F F (FF W) := IsScalarTower.of_algebraMap_eq' rfl

abbrev CurvePoint := (W.baseChange (FF W)).toAffine.Point

def fieldPointMap {A L : Type*} [Field A] [Field L] [Algebra A L]
    (V : WeierstrassCurve A) (e : L →ₐ[A] L) :
    (V.baseChange L).toAffine.Point →+ (V.baseChange L).toAffine.Point :=
  Point.map (W' := V) (S := A) e

def negPoint : CurvePoint W →+ CurvePoint W := fieldPointMap W (negAlg W)

/-- Generic points odd under the genuine geometric negation involution. -/
def oddPoints : AddSubgroup (CurvePoint W) where
  carrier := {P | negPoint W P = -P}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, hP, hQ, neg_add]
  neg_mem' := by
    intro P hP
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, hP]

lemma xRep_negPoint (P : CurvePoint W) (i : Fin 2) :
    (negPoint W P).xRep i = negFF W (P.xRep i) := by
  cases P with
  | zero =>
    change (0 : CurvePoint W).xRep i = negFF W ((0 : CurvePoint W).xRep i)
    fin_cases i <;> simp [Point.xRep]
  | some x y h => fin_cases i <;> simp [negPoint, fieldPointMap, Point.map_some, Point.xRep, negAlg]

lemma fixed_xRep (P : oddPoints W) (i : Fin 2) :
    negFF W (P.val.xRep i) = P.val.xRep i := by
  rw [← xRep_negPoint, P.property, Point.xRep_neg]

/-- Primitive polynomial coordinates projectively representing the actual
x-image of a point in the elliptic function field. -/
structure XRepData (P : CurvePoint W) where
  pair : Fin 2 → F[X]
  coprime : IsCoprime (pair 0) (pair 1)
  scale : FF W
  scale_ne : scale ≠ 0
  formula : ∀ i, algebraMap F[X] (FF W) (pair i) = scale * P.xRep i

lemma exists_xRepData (P : oddPoints W) : Nonempty (XRepData W P.val) := by
  cases hP : P.val with
  | zero =>
    refine ⟨⟨![1,0], isCoprime_one_left, 1, one_ne_zero, ?_⟩⟩
    intro i
    fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    have hx : negFF W x = x := by
      simpa [hP, Point.xRep] using fixed_xRep W P 0
    obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hx
    let u := algebraMap F[X] (FF W) r.denom
    have hu : u ≠ 0 := by
      exact (map_ne_zero_iff (algebraMap F[X] (FF W))
        (FaithfulSMul.algebraMap_injective F[X] (FF W))).mpr r.denom_ne_zero
    refine ⟨⟨![r.num, r.denom], r.isCoprime_num_denom, u, hu, ?_⟩⟩
    intro i
    fin_cases i
    · change algebraMap F[X] (FF W) r.num = u * x
      have hr' : algebraMap F[X] (FF W) r.num / u = x := by
        have hh := congrArg (algebraMap (RatFunc F) (FF W)) (RatFunc.num_div_denom r)
        rw [map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
          ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W)] at hh
        exact hh.trans hr
      exact (div_eq_iff hu).mp hr' |>.trans (mul_comm x u)
    · simp [Point.xRep, u]

def xRepData (P : oddPoints W) : XRepData W P.val := (exists_xRepData W P).some

def height (P : oddPoints W) : ℕ := NT0181Degree.height (xRepData W P).pair

lemma xRepData_primitive {P : CurvePoint W} (d : XRepData W P) :
    Ideal.span (Set.range d.pair) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨a,b,hab⟩ := d.coprime
  rw [← hab]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ a (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_left _ b (Ideal.subset_span ⟨1, rfl⟩))

lemma height_eq_data (P : oddPoints W) (d : XRepData W P.val) :
    height W P = NT0181Degree.height d.pair := by
  apply NT0181Degree.height_eq_of_primitive_scale
    (algebraMap F[X] (FF W)) (FaithfulSMul.algebraMap_injective F[X] (FF W))
    (xRepData_primitive W _) (xRepData_primitive W d)
    (t := (xRepData W P).scale / d.scale)
    (div_ne_zero (xRepData W P).scale_ne d.scale_ne)
  intro i
  rw [(xRepData W P).formula, d.formula]
  field_simp [d.scale_ne]

/-- An exact parallelogram law, with all four rational representatives
constructed from genuine generic curve points rather than assumed. -/
theorem height_parallelogram (P Q : oddPoints W) :
    height W (P+Q) + height W (P-Q) = 2 * height W P + 2 * height W Q := by
  let f := algebraMap F[X] (FF W)
  have hf : f.comp Polynomial.C = algebraMap F (FF W) := by ext c; rfl
  let xp := xRepData W P
  let xq := xRepData W Q
  let xr := xRepData W (P+Q)
  let xs := xRepData W (P-Q)
  have ht := NT0181Degree.x_degree_parallelogram W f (FaithfulSMul.algebraMap_injective F[X] (FF W))
  rw [hf] at ht
  exact ht P.val Q.val xp.pair xq.pair xr.pair xs.pair
    xp.coprime xq.coprime xr.coprime xs.coprime
    xp.scale xq.scale xr.scale xs.scale xp.scale_ne xq.scale_ne xr.scale_ne xs.scale_ne
    xp.formula xq.formula xr.formula xs.formula

/-- The genuine generic point. -/
def genericPoint : CurvePoint W := .some (NT0180Geometry.genericX W) (NT0180Geometry.genericY W)
  (Affine.equation_iff_nonsingular.mp (NT0180Geometry.genericXY_equation W))

lemma genericPoint_odd : genericPoint W ∈ oddPoints W := by
  change negPoint W (genericPoint W) = -genericPoint W
  simp only [negPoint, fieldPointMap, genericPoint, Point.map_some, Point.neg_some]
  rw [Point.some.injEq]
  exact ⟨negFF_x W, negFF_y W⟩

def genericOddPoint : oddPoints W := ⟨genericPoint W, genericPoint_odd W⟩


lemma height_fin_two (x : Fin 2 → F[X]) :
    NT0181Degree.height x = max (x 0).natDegree (x 1).natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · exact max_le (NT0181Degree.le_height x 0) (NT0181Degree.le_height x 1)

lemma height_zero : height W 0 = 0 := by
  let d : XRepData W (0 : CurvePoint W) :=
    ⟨![1,0], isCoprime_one_left, 1, one_ne_zero, by intro i; fin_cases i <;> simp [Point.xRep]⟩
  rw [height_eq_data W 0 d, height_fin_two]
  simp [d]

lemma height_genericPoint : height W (genericOddPoint W) = 1 := by
  let d : XRepData W (genericPoint W) :=
    ⟨![X,1], isCoprime_one_right, 1, one_ne_zero, by
      intro i
      fin_cases i
      · change algebraMap F[X] (FF W) X = 1 * NT0180Geometry.genericX W
        rw [one_mul, IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
        rfl
      · simp [genericPoint, Point.xRep]⟩
  rw [height_eq_data W (genericOddPoint W) d, height_fin_two]
  simp [d]

lemma fieldPointMap_comp {A L : Type*} [Field A] [Field L] [Algebra A L]
    (V : WeierstrassCurve A) (e f : L →ₐ[A] L) (P : (V.baseChange L).toAffine.Point) :
    fieldPointMap V f (fieldPointMap V e P) = fieldPointMap V (f.comp e) P :=
  Point.map_map e f P

lemma negPoint_frobenius (P : CurvePoint W) :
    negPoint W (NT0180Geometry.frobeniusHom W P) =
      NT0180Geometry.frobeniusHom W (negPoint W P) := by
  have he : (negAlg W).comp (FiniteField.frobeniusAlgHom F (FF W)) =
      (FiniteField.frobeniusAlgHom F (FF W)).comp (negAlg W) := by
    apply AlgHom.ext
    intro z
    exact map_pow (negAlg W) z (Fintype.card F)
  change fieldPointMap W (negAlg W)
      (fieldPointMap W (FiniteField.frobeniusAlgHom F (FF W)) P) =
    fieldPointMap W (FiniteField.frobeniusAlgHom F (FF W))
      (fieldPointMap W (negAlg W) P)
  rw [fieldPointMap_comp, he, fieldPointMap_comp]

def frobeniusOdd : oddPoints W →+ oddPoints W where
  toFun P := ⟨NT0180Geometry.frobeniusHom W P.val, by
    change negPoint W (NT0180Geometry.frobeniusHom W P.val) = _
    rw [negPoint_frobenius, P.property, map_neg]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.val Q.val)

lemma xRep_frobenius (P : CurvePoint W) (i : Fin 2) :
    (NT0180Geometry.frobeniusHom W P).xRep i = (P.xRep i) ^ Fintype.card F := by
  cases P with
  | zero =>
    change (0 : CurvePoint W).xRep i = ((0 : CurvePoint W).xRep i) ^ Fintype.card F
    fin_cases i <;> simp [Point.xRep, Fintype.card_ne_zero]
  | some x y h => fin_cases i <;> simp [NT0180Geometry.frobeniusHom, Point.map_some,
      Point.xRep, FiniteField.frobeniusAlgHom_apply]

/-- Frobenius multiplies the actual rational-coordinate height by q. -/
theorem height_frobenius (P : oddPoints W) :
    height W (frobeniusOdd W P) = Fintype.card F * height W P := by
  let p := xRepData W P
  let d : XRepData W (frobeniusOdd W P).val :=
    { pair := fun i => p.pair i ^ Fintype.card F
      coprime := p.coprime.pow
      scale := p.scale ^ Fintype.card F
      scale_ne := pow_ne_zero _ p.scale_ne
      formula := by
        intro i
        change algebraMap F[X] (FF W) (p.pair i ^ Fintype.card F) =
          p.scale ^ Fintype.card F * (NT0180Geometry.frobeniusHom W P.val).xRep i
        rw [map_pow, p.formula, mul_pow, xRep_frobenius] }
  rw [height_eq_data W (frobeniusOdd W P) d]
  change NT0181Degree.height (fun i => p.pair i ^ Fintype.card F) =
    Fintype.card F * NT0181Degree.height p.pair
  simp only [height_fin_two, Polynomial.natDegree_pow, mul_max]


end
end NT0180GenericHeight

/-! Pure quadratic-form construction copied inline from NT0179Reduction,
with attribution. The geometric parallelogram law used below is proved here,
not assumed. -/
namespace NT0180HeightQuadratic
section Parallelogram

variable {M : Type*} [AddCommGroup M] (d : M → ℤ)
    (hp : ∀ x y, d (x + y) + d (x - y) = 2 * d x + 2 * d y)

include hp

theorem degree_zero_of_parallelogram : d 0 = 0 := by
  have h := hp 0 0
  simp only [zero_add, sub_self] at h
  omega

/-- The parallelogram identity over the integers makes polarization additive;
there is no divisibility assumption on the polar values. -/
theorem polar_add_of_parallelogram (x x' y : M) :
    QuadraticMap.polar d (x + x') y =
      QuadraticMap.polar d x y + QuadraticMap.polar d x' y := by
  have h1 := hp (x + y) (x' + y)
  have h2 := hp (x + x' + y) y
  have h3 := hp x x'
  rw [show (x + y) + (x' + y) = (x + x' + y) + y by abel,
    show (x + y) - (x' + y) = x - x' by abel] at h1
  rw [show (x + x' + y) - y = x + x' by abel] at h2
  unfold QuadraticMap.polar
  omega

/-- Polarization as a homomorphism in its first variable. -/
def polarAddHom (y : M) : M →+ ℤ where
  toFun x := QuadraticMap.polar d x y
  map_zero' := by simp [QuadraticMap.polar, degree_zero_of_parallelogram d hp]
  map_add' x x' := polar_add_of_parallelogram d hp x x' y

theorem polar_zsmul_left_of_parallelogram (a : ℤ) (x y : M) :
    QuadraticMap.polar d (a • x) y = a * QuadraticMap.polar d x y := by
  exact (polarAddHom d hp y).map_zsmul x a

theorem polar_zsmul_right_of_parallelogram (a : ℤ) (x y : M) :
    QuadraticMap.polar d x (a • y) = a * QuadraticMap.polar d x y := by
  rw [QuadraticMap.polar_comm d x, polar_zsmul_left_of_parallelogram d hp,
    QuadraticMap.polar_comm d y]

theorem polar_self_of_parallelogram (x : M) :
    QuadraticMap.polar d x x = 2 * d x := by
  have h := hp x x
  rw [sub_self, degree_zero_of_parallelogram d hp] at h
  unfold QuadraticMap.polar
  omega

theorem degree_zsmul_of_parallelogram (a : ℤ) (x : M) :
    d (a • x) = (a * a) * d x := by
  have h := polar_self_of_parallelogram d hp (a • x)
  rw [polar_zsmul_left_of_parallelogram d hp,
    polar_zsmul_right_of_parallelogram d hp,
    polar_self_of_parallelogram d hp] at h
  nlinarith

/-- Package a degree function obeying the geometric parallelogram identity
as an integral quadratic form. -/
def quadraticDegreeOfParallelogram : QuadraticForm ℤ M :=
  QuadraticMap.ofPolar d
    (fun a x => degree_zsmul_of_parallelogram d hp a x)
    (polar_add_of_parallelogram d hp)
    (fun a x y => polar_zsmul_left_of_parallelogram d hp a x y)

end Parallelogram
end NT0180HeightQuadratic

namespace NT0180GenericHeight
open WeierstrassCurve NT0180Negation
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _

/-- The actual nonnegative integral quadratic form on generic odd points. -/
def quadraticHeight : QuadraticForm ℤ (oddPoints W) :=
  NT0180HeightQuadratic.quadraticDegreeOfParallelogram
    (fun P => (height W P : ℤ)) (by
      intro P Q
      dsimp only
      exact_mod_cast height_parallelogram W P Q)

@[simp] lemma quadraticHeight_apply (P : oddPoints W) :
    quadraticHeight W P = (height W P : ℤ) := rfl

lemma quadraticHeight_nonneg (P : oddPoints W) : 0 ≤ quadraticHeight W P := by
  exact Int.natCast_nonneg _

lemma quadraticHeight_genericPoint : quadraticHeight W (genericOddPoint W) = 1 := by
  simp [height_genericPoint]

lemma quadraticHeight_frobenius (P : oddPoints W) :
    quadraticHeight W (frobeniusOdd W P) = (Fintype.card F : ℤ) * quadraticHeight W P := by
  simp [height_frobenius]

/-- The geometric height now supplies a nonnegative quadratic form with the
correct identity and Frobenius values without any degree-form hypothesis. -/
theorem generic_hasse_discriminant :
    ((height W (genericOddPoint W - frobeniusOdd W (genericOddPoint W)) : ℤ) -
      Fintype.card F - 1)^2 ≤ 4 * (Fintype.card F : ℤ) := by
  let Q := quadraticHeight W
  let u := genericOddPoint W
  let v := frobeniusOdd W u
  let N : ℤ := height W (u-v)
  let q : ℤ := Fintype.card F
  have hu : Q u = 1 := quadraticHeight_genericPoint W
  have hv : Q v = q := by
    change quadraticHeight W (frobeniusOdd W (genericOddPoint W)) = (Fintype.card F : ℤ)
    rw [quadraticHeight_frobenius, quadraticHeight_genericPoint, mul_one]
  have hb : QuadraticMap.polar Q u v = 1+q-N := by
    have hh := QuadraticMap.map_add (Q : oddPoints W → ℤ) u (-v)
    rw [← sub_eq_add_neg, Q.map_neg, hu, hv, Q.polar_neg_right] at hh
    have hN : Q (u-v) = N := rfl
    rw [hN] at hh
    omega
  have hh := quadraticHeight_nonneg W ((1+q-N) • u + (-2 : ℤ) • v)
  change 0 ≤ Q ((1+q-N) • u + (-2 : ℤ) • v) at hh
  rw [QuadraticMap.map_add (Q : oddPoints W → ℤ), Q.map_smul, Q.map_smul,
    Q.polar_smul_left, Q.polar_smul_right, hu, hv, hb] at hh
  simp only [smul_eq_mul] at hh
  change (N-q-1)^2 ≤ 4*q
  nlinarith

end
end NT0180GenericHeight

end

/-! Inlined proof component: NT0180GenericPullback. -/
section

/-! General injectivity of the actual coordinate-ring pullback at any point
whose x-coordinate is transcendental. The norm argument uses the genuine
negation involution and avoids degree calculations for division polynomials. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GenericPullback
open WeierstrassCurve WeierstrassCurve.Affine Polynomial NT0180Negation
open LeanNTBench.EllipticCurve
open scoped Polynomial.Bivariate Classical
noncomputable section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

lemma norm_eq_mul_negCR (g : CR W) :
    algebraMap F[X] (CR W) (Algebra.norm F[X] g) = g * negCR W g := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  change (AdjoinRoot.of W.toAffine.polynomial)
    (Algebra.norm F[X] (p • (1 : CR W) + q • CoordinateRing.mk W.toAffine Y)) = _
  rw [CoordinateRing.coe_norm_smul_basis]
  simp only [map_mul, map_add, map_neg, map_sub, CoordinateRing.smul, mul_one]
  change (CoordinateRing.mk W.toAffine (C p) + CoordinateRing.mk W.toAffine (C q) * crY W) *
      (CoordinateRing.mk W.toAffine (C p) + CoordinateRing.mk W.toAffine (C q) *
        (-crY W - (CoordinateRing.mk W.toAffine (C (C W.a₁)) * crX W +
          CoordinateRing.mk W.toAffine (C (C W.a₃))))) = _
  change _ = _ * (negCR W (algebraMap F[X] (CR W) p) +
    negCR W (algebraMap F[X] (CR W) q) * negCR W (crY W))
  rw [negCR_polynomial, negCR_polynomial, negCR_y]
  let A : CR W := algebraMap F[X] (CR W) p
  let B : CR W := algebraMap F[X] (CR W) q
  let a1 : CR W := algebraMap F (CR W) W.a₁
  let a3 : CR W := algebraMap F (CR W) W.a₃
  change (A + B * crY W) * (A + B * (-crY W - (a1 * crX W + a3))) =
    (A + B * crY W) * (A + B * (-crY W - a1 * crX W - a3))
  ring

lemma coordinateRingPullback_polynomial (x y : FF W)
    (hxy : (W.baseChange (FF W)).toAffine.Equation x y) (p : F[X]) :
    coordinateRingPullback W W x y hxy (algebraMap F[X] (CR W) p) =
      Polynomial.aeval x p := by
  change coordinateRingPullback W W x y hxy (CoordinateRing.mk W.toAffine (C p)) = _
  simp [coordinateRingPullback, Polynomial.aeval_def]

/-- A point with transcendental x-coordinate induces an actual embedding of
the entire affine coordinate ring. -/
theorem coordinateRingPullback_injective (x y : FF W)
    (hxy : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental F x) :
    Function.Injective (coordinateRingPullback W W x y hxy) := by
  let f := coordinateRingPullback W W x y hxy
  have hxinj : Function.Injective (Polynomial.aeval x) := transcendental_iff_injective.mp hx
  intro a b hab
  apply sub_eq_zero.mp
  by_contra hn
  have hg : f (a-b) = 0 := by simpa only [map_sub, sub_eq_zero] using hab
  have hnorm : Algebra.norm F[X] (a-b) ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).mpr hn
  apply hnorm
  apply hxinj
  rw [map_zero, ← coordinateRingPullback_polynomial W x y hxy,
    norm_eq_mul_negCR, map_mul, hg, zero_mul]

end
end NT0180GenericPullback

end

/-! Inlined proof component: NT0180HeightPullback. -/
section

/-! NT0180: comparison of the actual generic-point quadratic height with
function-field extension degree. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180HeightPullback
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180GenericPullback LeanNTBench.EllipticCurve
open scoped Classical IntermediateField
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _

def rationalEmbedding : RatFunc F →ₐ[F] FF W where
  toRingHom := algebraMap (RatFunc F) (FF W)
  commutes' c := by
    change algebraMap (RatFunc F) (FF W) (algebraMap F (RatFunc F) c) = _
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W)]
    rfl

lemma height_affine_ratFunc (P : oddPoints W) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) (hP : P.val = Point.some x y h)
    (r : RatFunc F) (hr : algebraMap (RatFunc F) (FF W) r = x) :
    height W P = max r.num.natDegree r.denom.natDegree := by
  let u := algebraMap F[X] (FF W) r.denom
  have hu : u ≠ 0 := (map_ne_zero_iff (algebraMap F[X] (FF W))
    (FaithfulSMul.algebraMap_injective F[X] (FF W))).mpr r.denom_ne_zero
  let d : XRepData W P.val :=
    { pair := ![r.num,r.denom]
      coprime := r.isCoprime_num_denom
      scale := u
      scale_ne := hu
      formula := by
        intro i
        rw [hP]
        fin_cases i
        · change algebraMap F[X] (FF W) r.num = u*x
          have hh := congrArg (algebraMap (RatFunc F) (FF W)) (RatFunc.num_div_denom r)
          rw [map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
            ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W)] at hh
          exact ((div_eq_iff hu).mp (hh.trans hr)).trans (mul_comm x u)
        · simp [Point.xRep,u] }
  rw [height_eq_data W P d, height_fin_two]
  rfl

lemma transcendental_x_of_height_pos (P : oddPoints W) (hp : 0 < height W P)
    (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Nonsingular x y)
    (hP : P.val = Point.some x y h) : Transcendental F x := by
  have hx : negFF W x = x := by simpa [hP,Point.xRep] using fixed_xRep W P 0
  obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hx
  have hrnc : ¬∃ c, r = RatFunc.C c := by
    rintro ⟨c,rfl⟩
    rw [height_affine_ratFunc W P x y h hP _ hr] at hp
    simpa using hp
  rw [← hr]
  intro ha
  exact RatFunc.transcendental_of_ne_C r hrnc
    ((isAlgebraic_algHom_iff (rationalEmbedding W) (rationalEmbedding W).injective).mp ha)

def pointEmbedding (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental F x) : FF W →ₐ[F] FF W where
  toRingHom := functionFieldPullback W W x y h (coordinateRingPullback_injective W x y h hx)
  commutes' c := by
    change functionFieldPullback W W x y h _ (algebraMap F (FF W) c) = _
    rw [IsScalarTower.algebraMap_apply F (CR W) (FF W)]
    unfold functionFieldPullback
    rw [IsFractionRing.lift_algebraMap]
    change coordinateRingPullback W W x y h (CoordinateRing.mk W.toAffine (C (C c))) = _
    simp [coordinateRingPullback, ← IsScalarTower.algebraMap_apply F (CR W) (FF W)]

theorem pointEmbedding_x (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental F x) : pointEmbedding W x y h hx (NT0180Geometry.genericX W) = x := by
  change functionFieldPullback W W x y h (coordinateRingPullback_injective W x y h hx)
    (algebraMap (CR W) (FF W) (CoordinateRing.mk W.toAffine (C X))) = x
  rw [functionFieldPullback, IsFractionRing.lift_algebraMap]
  simp [coordinateRingPullback]

lemma genericX_ratFunc : NT0180Geometry.genericX W =
    algebraMap (RatFunc F) (FF W) RatFunc.X := by
  rw [← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
    IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
  rfl

/-- Rational-coordinate degree is preserved by the genuine x-line embedding. -/
lemma relfinrank_rational (r : RatFunc F) :
    IntermediateField.relfinrank
      (IntermediateField.adjoin F {algebraMap (RatFunc F) (FF W) r})
      (IntermediateField.adjoin F {NT0180Geometry.genericX W}) =
        max r.num.natDegree r.denom.natDegree := by
  let φ := rationalEmbedding W
  have hX : φ RatFunc.X = NT0180Geometry.genericX W := (genericX_ratFunc W).symm
  have ht : (⊤ : IntermediateField F (RatFunc F)).map φ =
      IntermediateField.adjoin F {NT0180Geometry.genericX W} := by
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton, hX]
  have hm := IntermediateField.relfinrank_map_map
    (IntermediateField.adjoin F {r}) (⊤ : IntermediateField F (RatFunc F)) φ
  rw [IntermediateField.adjoin_map, Set.image_singleton, ht,
    IntermediateField.relfinrank_top_right, RatFunc.finrank_eq_max_natDegree] at hm
  exact hm

/-- The actual field-image degree of the nonconstant generic point equals
its primitive polynomial x-height. -/
theorem field_degree_eq_height (P : oddPoints W) (hp : 0 < height W P)
    (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Nonsingular x y)
    (hP : P.val = Point.some x y h) :
    Module.finrank (pointEmbedding W x y h.left
      (transcendental_x_of_height_pos W P hp x y h hP)).fieldRange (FF W) = height W P := by
  let e := pointEmbedding W x y h.left (transcendental_x_of_height_pos W P hp x y h hP)
  let S := IntermediateField.adjoin F {NT0180Geometry.genericX W}
  have hxe : e (NT0180Geometry.genericX W) = x := pointEmbedding_x W x y h.left _
  have hxfix : negFF W x = x := by simpa [hP,Point.xRep] using fixed_xRep W P 0
  obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hxfix
  have hm : S.map e ≤ S := by
    rw [IntermediateField.adjoin_map,Set.image_singleton,hxe]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff,← hr]
    let φ := rationalEmbedding W
    have ht : (⊤ : IntermediateField F (RatFunc F)).map φ = S := by
      rw [← RatFunc.adjoin_X,IntermediateField.adjoin_map,Set.image_singleton]
      exact congrArg (fun z => IntermediateField.adjoin F {z}) (genericX_ratFunc W).symm
    rw [← ht]
    exact ⟨r,trivial,rfl⟩
  haveI : FiniteDimensional S (FF W) := by
    change FiniteDimensional (IntermediateField.adjoin F {NT0180Geometry.genericX W}) (FF W)
    rw [genericX_ratFunc]
    exact NT0190CharP.finiteDimensional_adjoin_generic_x W
  letI : Algebra (S.map e) S := (IntermediateField.inclusion hm).toAlgebra
  have hd : IntermediateField.relfinrank (S.map e) S = height W P := by
    change IntermediateField.relfinrank ((IntermediateField.adjoin F {NT0180Geometry.genericX W}).map e)
      (IntermediateField.adjoin F {NT0180Geometry.genericX W}) = _
    rw [IntermediateField.adjoin_map,Set.image_singleton,hxe,← hr,
      relfinrank_rational, height_affine_ratFunc W P x y h hP r hr]
  exact (NT0190FieldRangeDegree.finrank_fieldRange_eq_finrank_map e S hm).trans
    ((IntermediateField.relfinrank_eq_finrank_of_le hm).symm.trans hd)

end
end NT0180HeightPullback

end

/-! Inlined proof component: NT0180Translations. -/
section

/-! Genuine translations of the generic point and the induced function-field
embeddings. This supplies the automorphisms needed for a kernel-degree bound. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180Translations
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180GenericPullback NT0180HeightPullback
open LeanNTBench.EllipticCurve
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : DecidableEq (algebraicClosure F (FF W)) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

def pointBaseMap {A L M : Type*} [Field A] [Field L] [Field M]
    [Algebra A L] [Algebra A M] (V : WeierstrassCurve A) (e : L →ₐ[A] M) :
    (V.baseChange L).toAffine.Point →+ (V.baseChange M).toAffine.Point :=
  Point.map (W' := V) (S := A) e

def algebraicPoints : AddSubgroup (CurvePoint W) :=
  (pointBaseMap W (algebraicClosure F (FF W)).val).range

lemma some_mem_algebraicPoints (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) :
    Point.some x y h ∈ algebraicPoints W ↔ IsAlgebraic F x ∧ IsAlgebraic F y := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero => contradiction
    | some a b hab =>
      have hcoords := Point.some.inj hP
      exact ⟨hcoords.left ▸ (mem_algebraicClosure_iff.mp a.property),
        hcoords.right ▸ (mem_algebraicClosure_iff.mp b.property)⟩
  · rintro ⟨hx,hy⟩
    let a : algebraicClosure F (FF W) := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
    let b : algebraicClosure F (FF W) := ⟨y,mem_algebraicClosure_iff.mpr hy⟩
    have hab : (W.baseChange (algebraicClosure F (FF W))).toAffine.Nonsingular a b :=
      (W.toAffine.baseChange_nonsingular a b (algebraicClosure F (FF W)).val.injective).mp h
    exact ⟨Point.some a b hab,rfl⟩

/-- On a Weierstrass equation an algebraic x-coordinate forces y algebraic. -/
lemma algebraic_y_of_x (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Equation x y) (hx : IsAlgebraic F x) :
    IsAlgebraic F y := by
  let A := algebraicClosure F (FF W)
  let xA : A := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let a1 : A := algebraMap F A W.a₁
  let a2 : A := algebraMap F A W.a₂
  let a3 : A := algebraMap F A W.a₃
  let a4 : A := algebraMap F A W.a₄
  let a6 : A := algebraMap F A W.a₆
  let p : A[X] := X^2 + (C (a1*xA+a3)*X - C (xA^3+a2*xA^2+a4*xA+a6))
  have hm : p.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have he : aeval y p = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [p,map_add,map_pow,map_sub,map_mul,aeval_X,aeval_C]
    change y^2 + (((algebraMap F (FF W) W.a₁)*x + algebraMap F (FF W) W.a₃)*y -
      (x^3+(algebraMap F (FF W) W.a₂)*x^2+algebraMap F (FF W) W.a₄*x+
        algebraMap F (FF W) W.a₆)) = 0
    change y^2 + algebraMap F (FF W) W.a₁*x*y + algebraMap F (FF W) W.a₃*y =
      x^3+algebraMap F (FF W) W.a₂*x^2+algebraMap F (FF W) W.a₄*x+
        algebraMap F (FF W) W.a₆ at h
    linear_combination h
  exact (show IsIntegral A y from ⟨p,hm,he⟩).isAlgebraic.restrictScalars F

lemma generic_not_algebraic : genericPoint W ∉ algebraicPoints W := by
  intro h
  have hx := ((some_mem_algebraicPoints W _ _ _).mp h).left
  apply NT0190CharP.transcendental_generic_x W
  convert hx using 1
  rw [← RatFunc.algebraMap_X,← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
    IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
  rfl

lemma constant_mem_algebraicPoints (T : W.toAffine.Point) :
    pointBaseMap W (Algebra.ofId F (FF W)) T ∈ algebraicPoints W := by
  cases T with
  | zero => exact (algebraicPoints W).zero_mem
  | some x y h =>
    apply (some_mem_algebraicPoints W _ _ _).mpr
    exact ⟨isAlgebraic_algebraMap x,isAlgebraic_algebraMap y⟩

lemma generic_add_constant_not_algebraic (T : W.toAffine.Point) :
    genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T ∉ algebraicPoints W := by
  intro h
  apply generic_not_algebraic W
  simpa using (algebraicPoints W).sub_mem h (constant_mem_algebraicPoints W T)

lemma generic_add_constant_ne_zero (T : W.toAffine.Point) :
    genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T ≠ 0 := by
  intro h
  exact generic_add_constant_not_algebraic W T (h ▸ (algebraicPoints W).zero_mem)

lemma generic_add_constant_transcendental (T : W.toAffine.Point) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y)
    (hP : genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T = Point.some x y h) :
    Transcendental F x := by
  intro hx
  apply generic_add_constant_not_algebraic W T
  rw [hP]
  exact (some_mem_algebraicPoints W x y h).mpr ⟨hx,algebraic_y_of_x W x y h.left hx⟩


lemma pointEmbedding_y (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental F x) : pointEmbedding W x y h hx (NT0180Geometry.genericY W) = y := by
  change functionFieldPullback W W x y h (coordinateRingPullback_injective W x y h hx)
    (algebraMap (CR W) (FF W) (CoordinateRing.mk W.toAffine X)) = y
  rw [functionFieldPullback, IsFractionRing.lift_algebraMap]
  simp [coordinateRingPullback]

lemma pointEmbedding_generic (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) (hx : Transcendental F x) :
    fieldPointMap W (pointEmbedding W x y h.left hx) (genericPoint W) = Point.some x y h := by
  change Point.some _ _ _ = Point.some x y h
  rw [Point.some.injEq]
  exact ⟨pointEmbedding_x W x y h.left hx,pointEmbedding_y W x y h.left hx⟩

def translationEmbedding (T : W.toAffine.Point) : FF W →ₐ[F] FF W :=
  match hP : genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T with
  | .zero => False.elim (generic_add_constant_ne_zero W T hP)
  | .some x y h => pointEmbedding W x y h.left (generic_add_constant_transcendental W T x y h hP)

lemma translationEmbedding_generic (T : W.toAffine.Point) :
    fieldPointMap W (translationEmbedding W T) (genericPoint W) =
      genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T := by
  unfold translationEmbedding
  split
  · contradiction
  · rename_i x y h hP
    exact (pointEmbedding_generic W x y h _).trans hP.symm

lemma fieldPointMap_constant (e : FF W →ₐ[F] FF W) (T : W.toAffine.Point) :
    fieldPointMap W e (pointBaseMap W (Algebra.ofId F (FF W)) T) =
      pointBaseMap W (Algebra.ofId F (FF W)) T := by
  cases T with
  | zero => rfl
  | some x y h =>
    change Point.some (e (algebraMap F (FF W) x)) (e (algebraMap F (FF W) y)) _ =
      Point.some (algebraMap F (FF W) x) (algebraMap F (FF W) y) _
    rw [Point.some.injEq]
    exact ⟨e.commutes x,e.commutes y⟩

lemma algHom_ext_generic (e f : FF W →ₐ[F] FF W)
    (h : fieldPointMap W e (genericPoint W) = fieldPointMap W f (genericPoint W)) : e = f := by
  have hxy : e (NT0180Geometry.genericX W) = f (NT0180Geometry.genericX W) ∧
      e (NT0180Geometry.genericY W) = f (NT0180Geometry.genericY W) :=
    Point.some.inj h
  have he : e.toRingHom = f.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (CR W))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change e (algebraMap F (FF W) c) = f (algebraMap F (FF W) c)
        rw [e.commutes,f.commutes]
      · exact hxy.left
    · exact hxy.right
  apply AlgHom.ext
  intro z
  exact congrArg (fun k : FF W →+* FF W => k z) he

lemma translationEmbedding_comp_neg (T : W.toAffine.Point) :
    (translationEmbedding W T).comp (translationEmbedding W (-T)) = AlgHom.id F (FF W) := by
  apply algHom_ext_generic W
  rw [← fieldPointMap_comp,translationEmbedding_generic,map_add,
    translationEmbedding_generic,fieldPointMap_constant]
  change (genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T) +
    pointBaseMap W (Algebra.ofId F (FF W)) (-T) = genericPoint W
  have hn : pointBaseMap W (Algebra.ofId F (FF W)) (-T) =
      -(pointBaseMap W (Algebra.ofId F (FF W)) T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      change Point.some _ _ _ = Point.some _ _ _
      rw [Point.some.injEq]
      constructor
      · rfl
      · change algebraMap F (FF W) (-y-W.a₁*x-W.a₃) =
          -(algebraMap F (FF W) y)-algebraMap F (FF W) W.a₁*algebraMap F (FF W) x-
            algebraMap F (FF W) W.a₃
        simp
  rw [hn,add_neg_cancel_right]

def translationEquiv (T : W.toAffine.Point) : FF W ≃ₐ[F] FF W :=
  AlgEquiv.ofAlgHom (translationEmbedding W T) (translationEmbedding W (-T))
    (translationEmbedding_comp_neg W T)
    (by simpa only [neg_neg] using translationEmbedding_comp_neg W (-T))

lemma translationEmbedding_injective : Function.Injective (translationEmbedding W) := by
  intro T U h
  have hh := congrArg (fun e => fieldPointMap W e (genericPoint W)) h
  dsimp only at hh
  rw [translationEmbedding_generic,translationEmbedding_generic] at hh
  exact Point.map_injective (Algebra.ofId F (FF W)) (add_left_cancel hh)

end
end NT0180Translations

end

/-! Inlined proof component: NT0180KernelDegree. -/
section

/-! Genuine kernel-degree lower bound for the Lang map, via translation
embeddings fixing its actual function-field image. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180KernelDegree
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180HeightPullback NT0180Translations
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

def oddEmbedding (P : oddPoints W) (hp : 0 < height W P) : FF W →ₐ[F] FF W :=
  match hP : P.val with
  | .zero => False.elim (by
      have heq : P = 0 := Subtype.ext hP
      simpa [heq,height_zero] using hp)
  | .some x y h => pointEmbedding W x y h.left (transcendental_x_of_height_pos W P hp x y h hP)

lemma oddEmbedding_generic (P : oddPoints W) (hp : 0 < height W P) :
    fieldPointMap W (oddEmbedding W P hp) (genericPoint W) = P.val := by
  unfold oddEmbedding
  split
  · contradiction
  · rename_i x y h hP
    exact (pointEmbedding_generic W x y h _).trans hP.symm

lemma oddEmbedding_degree (P : oddPoints W) (hp : 0 < height W P) :
    Module.finrank (oddEmbedding W P hp).fieldRange (FF W) = height W P := by
  unfold oddEmbedding
  split
  · rename_i hP
    have heq : P = 0 := Subtype.ext hP
    simpa [heq,height_zero] using hp
  · rename_i x y h hP
    exact field_degree_eq_height W P hp x y h hP

lemma fieldPointMap_frobenius (e : FF W →ₐ[F] FF W) (P : CurvePoint W) :
    fieldPointMap W e (NT0180Geometry.frobeniusHom W P) =
      NT0180Geometry.frobeniusHom W (fieldPointMap W e P) := by
  have he : e.comp (FiniteField.frobeniusAlgHom F (FF W)) =
      (FiniteField.frobeniusAlgHom F (FF W)).comp e := by
    apply AlgHom.ext
    intro z
    exact map_pow e z (Fintype.card F)
  change fieldPointMap W e (fieldPointMap W (FiniteField.frobeniusAlgHom F (FF W)) P) =
    fieldPointMap W (FiniteField.frobeniusAlgHom F (FF W)) (fieldPointMap W e P)
  rw [fieldPointMap_comp,he,fieldPointMap_comp]

/-- Any distinct translations fixing an embedded function field are bounded
by its genuine field extension degree, without a separability assumption. -/
lemma card_translation_fixed_le (e : FF W →ₐ[F] FF W)
    [FiniteDimensional e.fieldRange (FF W)] {ι : Type*} (t : ι → W.toAffine.Point)
    (ht : Function.Injective t)
    (hfix : ∀ i, (translationEmbedding W (t i)).comp e = e) :
    Nat.card ι ≤ Module.finrank e.fieldRange (FF W) := by
  let f : ι → (FF W →ₐ[e.fieldRange] FF W) := fun i =>
    { toRingHom := (translationEmbedding W (t i)).toRingHom
      commutes' := by
        intro s
        obtain ⟨z,hz⟩ := s.property
        change translationEmbedding W (t i) s.val = s.val
        rw [← hz]
        exact AlgHom.congr_fun (hfix i) z }
  have hf : Function.Injective f := by
    intro i j hij
    apply ht
    apply translationEmbedding_injective W
    apply AlgHom.ext
    intro z
    exact congrArg (fun a : FF W →ₐ[e.fieldRange] FF W => a z) hij
  exact (Nat.card_le_card_of_injective f hf).trans
    (by simpa only [Nat.card_eq_fintype_card] using
      (AlgHom.card_le (F := e.fieldRange) (K := FF W)))

def langPoint : oddPoints W := genericOddPoint W - frobeniusOdd W (genericOddPoint W)

lemma langPoint_height_pos : 0 < height W (langPoint W) := by
  have hd := generic_hasse_discriminant W
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  by_contra hp
  have hz : height W (langPoint W) = 0 := Nat.eq_zero_of_not_pos hp
  change ((height W (langPoint W) : ℤ) - Fintype.card F - 1)^2 ≤ 4*(Fintype.card F : ℤ) at hd
  rw [hz,Nat.cast_zero] at hd
  nlinarith

def langEmbedding : FF W →ₐ[F] FF W := oddEmbedding W (langPoint W) (langPoint_height_pos W)

lemma translation_fixes_lang (T : W.toAffine.Point) :
    (translationEmbedding W T).comp (langEmbedding W) = langEmbedding W := by
  apply algHom_ext_generic W
  rw [← fieldPointMap_comp]
  change fieldPointMap W (translationEmbedding W T)
      (fieldPointMap W (oddEmbedding W (langPoint W) (langPoint_height_pos W)) (genericPoint W)) = _
  rw [oddEmbedding_generic]
  change fieldPointMap W (translationEmbedding W T)
      (genericPoint W - NT0180Geometry.frobeniusHom W (genericPoint W)) =
    fieldPointMap W (oddEmbedding W (langPoint W) (langPoint_height_pos W)) (genericPoint W)
  rw [oddEmbedding_generic,map_sub,translationEmbedding_generic,fieldPointMap_frobenius,
    translationEmbedding_generic,map_add]
  have hc : NT0180Geometry.frobeniusHom W (pointBaseMap W (Algebra.ofId F (FF W)) T) =
      pointBaseMap W (Algebra.ofId F (FF W)) T :=
    fieldPointMap_constant W (FiniteField.frobeniusAlgHom F (FF W)) T
  rw [hc]
  change (genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T) -
      (NT0180Geometry.frobeniusHom W (genericPoint W) + pointBaseMap W (Algebra.ofId F (FF W)) T) =
    genericPoint W - NT0180Geometry.frobeniusHom W (genericPoint W)
  abel

/-- An unconditional arithmetic lower bound: every rational point contributes
one distinct embedding over the Lang image, so actual point count ≤ height. -/
theorem rational_card_le_lang_height : Nat.card W.toAffine.Point ≤ height W (langPoint W) := by
  have hd : Module.finrank (langEmbedding W).fieldRange (FF W) = height W (langPoint W) :=
    oddEmbedding_degree W _ _
  letI : FiniteDimensional (langEmbedding W).fieldRange (FF W) :=
    Module.finite_of_finrank_pos (by rw [hd]; exact langPoint_height_pos W)
  exact (card_translation_fixed_le W (langEmbedding W) id Function.injective_id
    (translation_fixes_lang W)).trans_eq hd

end
end NT0180KernelDegree

end

/-! Inlined proof component: NT0180CompositionDegree. -/
section

/-! Multiplicativity of genuine image-field extension degree. -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace NT0180CompositionDegree
open scoped IntermediateField
noncomputable section
variable {A L : Type*} [Field A] [Field L] [Algebra A L]

lemma range_comp (e f : L →ₐ[A] L) : (e.comp f).fieldRange = f.fieldRange.map e := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩

/-- Total function-field degree is multiplicative, including inseparable degree. -/
theorem finrank_fieldRange_comp (e f : L →ₐ[A] L) :
    Module.finrank (e.comp f).fieldRange L =
      Module.finrank e.fieldRange L * Module.finrank f.fieldRange L := by
  let T := (e.comp f).fieldRange
  let S := e.fieldRange
  have hTS : T ≤ S := by
    rintro z ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  letI : Algebra T S := (IntermediateField.inclusion hTS).toAlgebra
  letI : IsScalarTower T S L := IsScalarTower.of_algebraMap_eq' rfl
  let eF : f.fieldRange ≃+* T :=
    ((IntermediateField.equivMap f.fieldRange e).trans
      (IntermediateField.equivOfEq (range_comp e f).symm)).toRingEquiv
  let eL : L ≃+* S := (AlgEquiv.ofInjective e e.injective).toRingEquiv
  have hsq : (algebraMap T S).comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap f.fieldRange L) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    rfl
  have hd : Module.finrank f.fieldRange L = Module.finrank T S :=
    Algebra.finrank_eq_of_equiv_equiv eF eL hsq
  simpa only [T,S,← hd,mul_comm] using (Module.finrank_mul_finrank T S L).symm

end
end NT0180CompositionDegree

end

/-! Inlined proof component: NT0180PolynomialHeight. -/
section

/-! The actual quadratic height of Frobenius polynomial expressions and its
multiplicativity through genuine function-field composition. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180PolynomialHeight
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180HeightPullback NT0180Translations NT0180KernelDegree
open scoped Classical IntermediateField
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

def polynomialAction : ℤ[X] →+* Module.End ℤ (oddPoints W) :=
  Polynomial.eval₂RingHom' (Int.castRingHom _) (frobeniusOdd W).toIntLinearMap
    (fun z => Int.cast_commute z _)

@[simp] lemma polynomialAction_C (z : ℤ) : polynomialAction W (C z) = z := by
  simp [polynomialAction,Polynomial.eval₂RingHom']

@[simp] lemma polynomialAction_X : polynomialAction W X = (frobeniusOdd W).toIntLinearMap := by
  simp [polynomialAction,Polynomial.eval₂RingHom']

def polynomialPoint : ℤ[X] →ₗ[ℤ] oddPoints W :=
  ({ toFun := fun f => polynomialAction W f (genericOddPoint W)
     map_zero' := by simp
     map_add' := by intro f g; simp } : ℤ[X] →+ oddPoints W).toIntLinearMap

@[simp] lemma polynomialPoint_apply (f : ℤ[X]) :
    polynomialPoint W f = polynomialAction W f (genericOddPoint W) := rfl

lemma map_polynomial_action (e : FF W →ₐ[F] FF W) (f : ℤ[X])
    (P Q : oddPoints W) (hPQ : fieldPointMap W e P.val = Q.val) :
    fieldPointMap W e ((polynomialAction W f) P).val = ((polynomialAction W f) Q).val := by
  induction f using Polynomial.induction_on with
  | C z => simpa using congrArg (fun R : CurvePoint W => z • R) hPQ
  | add f g hf hg => simpa using congrArg₂ (fun R S : CurvePoint W => R+S) hf hg
  | monomial n z ih =>
    have hp : C z * X^(n+1) = X*(C z*X^n) := by ring
    rw [hp,map_mul,polynomialAction_X]
    change fieldPointMap W e
      (NT0180Geometry.frobeniusHom W (((polynomialAction W (C z*X^n)) P).val)) =
      NT0180Geometry.frobeniusHom W (((polynomialAction W (C z*X^n)) Q).val)
    rw [fieldPointMap_frobenius,ih]

lemma height_add_of_zero (P Q : oddPoints W) (hP : height W P = 0) (hQ : height W Q = 0) :
    height W (P+Q) = 0 := by
  have h := height_parallelogram W P Q
  omega

lemma height_zsmul_of_zero (P : oddPoints W) (hP : height W P = 0) (z : ℤ) :
    height W (z • P) = 0 := by
  have h : quadraticHeight W P = 0 := by
    change (height W P : ℤ) = 0
    exact_mod_cast hP
  have hh : quadraticHeight W (z • P) = 0 := by rw [(quadraticHeight W).map_smul,h]; simp
  change (height W (z • P) : ℤ) = 0 at hh
  exact_mod_cast hh

lemma height_action_of_zero (P : oddPoints W) (hP : height W P = 0) (f : ℤ[X]) :
    height W ((polynomialAction W f) P) = 0 := by
  induction f using Polynomial.induction_on with
  | C z =>
    rw [polynomialAction_C,Module.End.intCast_apply]
    exact height_zsmul_of_zero W P hP z
  | add f g hf hg =>
    rw [map_add,LinearMap.add_apply]
    exact height_add_of_zero W _ _ hf hg
  | monomial n z ih =>
    have hp : C z * X^(n+1) = X*(C z*X^n) := by ring
    rw [hp,map_mul,polynomialAction_X]
    change height W (frobeniusOdd W ((polynomialAction W (C z*X^n)) P)) = 0
    rw [height_frobenius,ih,mul_zero]

/-- Any F-embedding carrying the generic point to P has degree equal to P's
height. Nonconstancy is supplied by the embedding, not assumed separately. -/
lemma embedding_degree_of_generic (e : FF W →ₐ[F] FF W) (P : oddPoints W)
    (hP : fieldPointMap W e (genericPoint W) = P.val) :
    Module.finrank e.fieldRange (FF W) = height W P := by
  cases hPv : P.val with
  | zero =>
    rw [hPv] at hP
    contradiction
  | some x y h =>
    have hxy := Point.some.inj (hP.trans hPv)
    have hxe : e (NT0180Geometry.genericX W) = x := hxy.left
    let S := IntermediateField.adjoin F {NT0180Geometry.genericX W}
    have hxfix : negFF W x = x := by simpa [hPv,Point.xRep] using fixed_xRep W P 0
    obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hxfix
    have hm : S.map e ≤ S := by
      rw [IntermediateField.adjoin_map,Set.image_singleton,hxe]
      apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff,← hr]
      let φ := rationalEmbedding W
      have ht : (⊤ : IntermediateField F (RatFunc F)).map φ = S := by
        rw [← RatFunc.adjoin_X,IntermediateField.adjoin_map,Set.image_singleton]
        exact congrArg (fun z => IntermediateField.adjoin F {z}) (genericX_ratFunc W).symm
      rw [← ht]
      exact ⟨r,trivial,rfl⟩
    haveI : FiniteDimensional S (FF W) := by
      change FiniteDimensional (IntermediateField.adjoin F {NT0180Geometry.genericX W}) (FF W)
      rw [genericX_ratFunc]
      exact NT0190CharP.finiteDimensional_adjoin_generic_x W
    letI : Algebra (S.map e) S := (IntermediateField.inclusion hm).toAlgebra
    have hd : IntermediateField.relfinrank (S.map e) S = height W P := by
      change IntermediateField.relfinrank ((IntermediateField.adjoin F {NT0180Geometry.genericX W}).map e)
        (IntermediateField.adjoin F {NT0180Geometry.genericX W}) = _
      rw [IntermediateField.adjoin_map,Set.image_singleton,hxe,← hr,
        relfinrank_rational,height_affine_ratFunc W P x y h hPv r hr]
    exact (NT0190FieldRangeDegree.finrank_fieldRange_eq_finrank_map e S hm).trans
      ((IntermediateField.relfinrank_eq_finrank_of_le hm).symm.trans hd)

lemma polynomialPoint_mul (f g : ℤ[X]) :
    polynomialPoint W (f*g) = polynomialAction W f (polynomialPoint W g) := by
  simp only [polynomialPoint_apply,map_mul,Module.End.mul_apply]

/-- Actual generic Frobenius-polynomial height is multiplicative, with no
quadratic or multiplicativity certificate in the hypotheses. -/
theorem height_polynomial_mul (f g : ℤ[X]) :
    height W (polynomialPoint W (f*g)) =
      height W (polynomialPoint W f) * height W (polynomialPoint W g) := by
  by_cases hf : height W (polynomialPoint W f) = 0
  · rw [mul_comm f g,polynomialPoint_mul,height_action_of_zero W _ hf g,hf,zero_mul]
  by_cases hg : height W (polynomialPoint W g) = 0
  · rw [polynomialPoint_mul,height_action_of_zero W _ hg f,hg,mul_zero]
  let ef := oddEmbedding W (polynomialPoint W f) (Nat.pos_of_ne_zero hf)
  let eg := oddEmbedding W (polynomialPoint W g) (Nat.pos_of_ne_zero hg)
  have hef : fieldPointMap W ef (genericPoint W) = (polynomialPoint W f).val :=
    oddEmbedding_generic W _ _
  have heg : fieldPointMap W eg (genericPoint W) = (polynomialPoint W g).val :=
    oddEmbedding_generic W _ _
  have hcomp : fieldPointMap W (ef.comp eg) (genericPoint W) = (polynomialPoint W (f*g)).val := by
    rw [← fieldPointMap_comp,heg]
    have hh := map_polynomial_action W ef g (genericOddPoint W) (polynomialPoint W f) hef
    change fieldPointMap W ef (polynomialPoint W g).val = _ at hh
    rw [mul_comm f g,polynomialPoint_mul]
    exact hh
  rw [← embedding_degree_of_generic W (ef.comp eg) _ hcomp,
    NT0180CompositionDegree.finrank_fieldRange_comp,
    embedding_degree_of_generic W ef _ hef,embedding_degree_of_generic W eg _ heg]

def polynomialQuadraticHeight : QuadraticForm ℤ ℤ[X] := (quadraticHeight W).comp (polynomialPoint W)

lemma polynomialQuadraticHeight_apply (f : ℤ[X]) :
    polynomialQuadraticHeight W f = height W (polynomialPoint W f) := rfl

lemma polynomialQuadraticHeight_mul (f g : ℤ[X]) :
    polynomialQuadraticHeight W (f*g) = polynomialQuadraticHeight W f * polynomialQuadraticHeight W g := by
  change (height W (polynomialPoint W (f*g)) : ℤ) =
    (height W (polynomialPoint W f) : ℤ) * (height W (polynomialPoint W g) : ℤ)
  exact_mod_cast height_polynomial_mul W f g

end
end NT0180PolynomialHeight

end

/-! Inlined proof component: NT0180LangSeparable. -/
section

/-! Algebraic separability of the genuine Lang function-field embedding.
The universal derivation kills the Lang image and q-powers; the generic point
is their sum, so the universal derivation vanishes. No regular-map or
separability certificate is assumed. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180LangSeparable
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180HeightPullback NT0180Translations NT0180KernelDegree
open scoped Classical IntermediateField
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

def pointsOver (S : IntermediateField F (FF W)) : AddSubgroup (CurvePoint W) :=
  letI : DecidableEq S := Classical.decEq _
  (pointBaseMap W S.val).range

lemma some_mem_pointsOver (S : IntermediateField F (FF W)) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) :
    Point.some x y h ∈ pointsOver W S ↔ x ∈ S ∧ y ∈ S := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero => contradiction
    | some a b hab =>
      have hcoords := Point.some.inj hP
      exact ⟨hcoords.left ▸ a.property,hcoords.right ▸ b.property⟩
  · rintro ⟨hx,hy⟩
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have hab : (W.baseChange S).toAffine.Nonsingular a b :=
      (W.toAffine.baseChange_nonsingular a b S.val.injective).mp h
    exact ⟨Point.some a b hab,rfl⟩

lemma pointsOver_mono {S T : IntermediateField F (FF W)} (hST : S ≤ T) :
    pointsOver W S ≤ pointsOver W T := by
  intro P hP
  cases P with
  | zero => exact (pointsOver W T).zero_mem
  | some x y h =>
    obtain ⟨hx,hy⟩ := (some_mem_pointsOver W S x y h).mp hP
    exact (some_mem_pointsOver W T x y h).mpr ⟨hST hx,hST hy⟩

lemma generic_xy_generate (S : IntermediateField F (FF W))
    (hx : NT0180Geometry.genericX W ∈ S) (hy : NT0180Geometry.genericY W ∈ S) : S = ⊤ := by
  have hp : ∀ p : F[X], algebraMap F[X] (FF W) p ∈ S := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => exact S.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
    | monomial n c =>
      rw [map_mul,map_pow]
      have hx' : algebraMap F[X] (FF W) X ∈ S := by
        rw [IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
        exact hx
      exact S.mul_mem (S.algebraMap_mem c) (pow_mem hx' (n+1))
  have ha : ∀ a : CR W, algebraMap (CR W) (FF W) a ∈ S := by
    intro a
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    rw [CoordinateRing.smul,CoordinateRing.smul]
    change algebraMap (CR W) (FF W)
      (algebraMap F[X] (CR W) p * 1 + algebraMap F[X] (CR W) q * crY W) ∈ S
    simp only [map_add,map_mul,map_one,mul_one,
      ← IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
    exact S.add_mem (hp p) (S.mul_mem (hp q) hy)
  apply top_unique
  intro z _
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (CR W) z
  exact S.div_mem (ha a) (ha b)

variable {M : Type*} [AddCommGroup M] [Module (FF W) M]

def derivationConstants (S : IntermediateField F (FF W)) [Module S M]
    (D : Derivation S (FF W) M) : IntermediateField F (FF W) :=
  ({ carrier := {z | D z = 0}
     zero_mem' := map_zero D
     one_mem' := D.map_one_eq_zero
     add_mem' := by
       intro a b ha hb
       change D a = 0 at ha
       change D b = 0 at hb
       change D (a+b) = 0
       simp [ha,hb]
     neg_mem' := by
       intro a ha
       change D a = 0 at ha
       change D (-a) = 0
       simp [ha]
     mul_mem' := by
       intro a b ha hb
       change D a = 0 at ha
       change D b = 0 at hb
       change D (a*b) = 0
       simp [D.leibniz,ha,hb]
     inv_mem' := by
       intro a ha
       change D a = 0 at ha
       change D a⁻¹ = 0
       simp [D.leibniz_inv,ha] } : Subfield (FF W)).toIntermediateField (by
      intro c
      change D (algebraMap S (FF W) ⟨algebraMap F (FF W) c,S.algebraMap_mem c⟩) = 0
      exact D.map_algebraMap _)

lemma le_derivationConstants (S : IntermediateField F (FF W)) [Module S M]
    (D : Derivation S (FF W) M) : S ≤ derivationConstants W S D := by
  intro z hz
  change D (algebraMap S (FF W) ⟨z,hz⟩) = 0
  exact D.map_algebraMap _

lemma qpow_mem_constants (S : IntermediateField F (FF W)) [Module S M]
    (D : Derivation S (FF W) M) (z : FF W) : z^Fintype.card F ∈ derivationConstants W S D := by
  change D (z^Fintype.card F) = 0
  have hq : (Fintype.card F : FF W) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap F (FF W)) (Nat.cast_card_eq_zero F)
  rw [D.leibniz_pow,← Nat.cast_smul_eq_nsmul (FF W),hq,zero_smul]

lemma lang_derivation_eq_zero [Module (langEmbedding W).fieldRange M]
    (D : Derivation (langEmbedding W).fieldRange (FF W) M) : D = 0 := by
  let S := (langEmbedding W).fieldRange
  let C := derivationConstants W S D
  have hLang : (langPoint W).val ∈ pointsOver W S := by
    rw [← oddEmbedding_generic W (langPoint W) (langPoint_height_pos W)]
    change Point.some _ _ _ ∈ pointsOver W S
    apply (some_mem_pointsOver W S _ _ _).mpr
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  have hLangC : (langPoint W).val ∈ pointsOver W C :=
    pointsOver_mono W (le_derivationConstants W S D) hLang
  have hFrob : NT0180Geometry.frobeniusHom W (genericPoint W) ∈ pointsOver W C := by
    change Point.some ((NT0180Geometry.genericX W)^Fintype.card F)
      ((NT0180Geometry.genericY W)^Fintype.card F) _ ∈ pointsOver W C
    exact (some_mem_pointsOver W C _ _ _).mpr
      ⟨qpow_mem_constants W S D _,qpow_mem_constants W S D _⟩
  have hG : genericPoint W ∈ pointsOver W C := by
    have hh := (pointsOver W C).add_mem hLangC hFrob
    change (genericPoint W - NT0180Geometry.frobeniusHom W (genericPoint W)) +
      NT0180Geometry.frobeniusHom W (genericPoint W) ∈ pointsOver W C at hh
    simpa using hh
  obtain ⟨hx,hy⟩ := (some_mem_pointsOver W C _ _ _).mp hG
  have hC : C = ⊤ := generic_xy_generate W C hx hy
  apply Derivation.ext
  intro z
  have hz : z ∈ C := hC ▸ IntermediateField.mem_top
  exact hz

/-- The actual Lang image is a finite separable subfield. -/
theorem langEmbedding_isSeparable : Algebra.IsSeparable (langEmbedding W).fieldRange (FF W) := by
  let S := (langEmbedding W).fieldRange
  have hd : Module.finrank S (FF W) = height W (langPoint W) := oddEmbedding_degree W _ _
  letI : FiniteDimensional S (FF W) := Module.finite_of_finrank_pos
    (by rw [hd]; exact langPoint_height_pos W)
  have hD : KaehlerDifferential.D S (FF W) = 0 := lang_derivation_eq_zero W _
  letI : Algebra.FormallyUnramified S (FF W) := by
    constructor
    suffices (⊤ : Submodule (FF W) (KaehlerDifferential S (FF W))) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun y => this trivial
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    change KaehlerDifferential.D S (FF W) z = 0
    rw [hD]
    rfl
  exact Algebra.FormallyUnramified.isSeparable S (FF W)

end
end NT0180LangSeparable

end

/-! Inlined proof component: NT0180LangCounting. -/
section

/-! The height of the genuine Lang map is the actual rational-point count.
The finite-field descent proofs are copied inline from NT0180Reduction. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180LangCounting
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180HeightPullback NT0180Translations NT0180KernelDegree
open NT0180LangSeparable
open scoped Classical
noncomputable section
lemma finite_field_range {G K : Type*} [Field G] [Fintype G] [Field K]
    (f : G →+* K) (z : K) :
    z ^ Fintype.card G = z ↔ ∃ a : G, f a = z := by
  classical
  constructor
  · intro hz
    let P : Polynomial G := Polynomial.X ^ Fintype.card G - Polynomial.X
    have hdeg : P.roots.card = P.natDegree := by
      dsimp [P]
      rw [FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq G Fintype.one_lt_card]
      simp
    have hm := Polynomial.roots_map_of_injective_of_card_eq_natDegree f.injective hdeg
    have hzroot : z ∈ (P.map f).roots := by
      apply (Polynomial.mem_roots ?_).mpr
      · simpa [P, Polynomial.IsRoot.def] using sub_eq_zero.mpr hz
      · simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
        exact FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
    rw [← hm] at hzroot
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hzroot
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

lemma point_fixed_card {F G K : Type*} [Field F] [Field G] [Field K]
    [Algebra F G] [Algebra F K] (W : WeierstrassCurve F)
    (f : G →ₐ[F] K) (σ : K →ₐ[F] K)
    (hσ : ∀ z : K, σ z = z ↔ ∃ a : G, f a = z) :
    Nat.card {P : (W.baseChange K).toAffine.Point //
      WeierstrassCurve.Affine.Point.map (W' := W) (S := F) σ P = P} =
      Nat.card (W.baseChange G).toAffine.Point := by
  classical
  let m := WeierstrassCurve.Affine.Point.map (W' := W) (S := F) f
  have hfix (P : (W.baseChange G).toAffine.Point) :
      WeierstrassCurve.Affine.Point.map (W' := W) (S := F) σ (m P) = m P := by
    cases P with
    | zero => rfl
    | some x y h =>
      change WeierstrassCurve.Affine.Point.some _ _ _ =
        WeierstrassCurve.Affine.Point.some _ _ _
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(hσ (f x)).mpr ⟨x, rfl⟩, (hσ (f y)).mpr ⟨y, rfl⟩⟩
  let toFixed : (W.baseChange G).toAffine.Point →
      {P : (W.baseChange K).toAffine.Point //
        WeierstrassCurve.Affine.Point.map (W' := W) (S := F) σ P = P} :=
    fun P => ⟨m P, hfix P⟩
  have hinj : Function.Injective toFixed := by
    intro P Q h
    exact WeierstrassCurve.Affine.Point.map_injective f (congrArg Subtype.val h)
  have hsurj : Function.Surjective toFixed := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hP
      obtain ⟨u, hu⟩ := (hσ x).mp hx
      obtain ⟨v, hv⟩ := (hσ y).mp hy
      have hns : (W.baseChange G).toAffine.Nonsingular u v := by
        apply (W.toAffine.baseChange_nonsingular u v f.injective).mp
        simpa [hu, hv] using h
      refine ⟨WeierstrassCurve.Affine.Point.some u v hns, ?_⟩
      apply Subtype.ext
      change WeierstrassCurve.Affine.Point.some _ _ _ =
        WeierstrassCurve.Affine.Point.some _ _ _
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hu, hv⟩
  exact (Nat.card_congr (Equiv.ofBijective toFixed ⟨hinj, hsurj⟩)).symm


variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl
variable {M : Type*} [Field M] [Algebra F M]
local instance : DecidableEq M := Classical.decEq _

lemma pointBaseMap_frobenius (f : FF W →ₐ[F] M) (P : CurvePoint W) :
    pointBaseMap W f (NT0180Geometry.frobeniusHom W P) =
      fieldPointMap W (FiniteField.frobeniusAlgHom F M) (pointBaseMap W f P) := by
  have he : f.comp (FiniteField.frobeniusAlgHom F (FF W)) =
      (FiniteField.frobeniusAlgHom F M).comp f := by
    apply AlgHom.ext
    intro z
    exact map_pow f z (Fintype.card F)
  change Point.map f (Point.map (FiniteField.frobeniusAlgHom F (FF W)) P) =
    Point.map (FiniteField.frobeniusAlgHom F M) (Point.map f P)
  rw [Point.map_map,he,Point.map_map]

lemma langExpression_map (f : FF W →ₐ[F] M) :
    pointBaseMap W f (langPoint W).val =
      pointBaseMap W f (genericPoint W) -
        fieldPointMap W (FiniteField.frobeniusAlgHom F M) (pointBaseMap W f (genericPoint W)) := by
  change pointBaseMap W f (genericPoint W - NT0180Geometry.frobeniusHom W (genericPoint W)) = _
  rw [map_sub,pointBaseMap_frobenius]

lemma algHom_ext_generic (e f : FF W →ₐ[F] M)
    (h : pointBaseMap W e (genericPoint W) = pointBaseMap W f (genericPoint W)) : e = f := by
  have hxy : e (NT0180Geometry.genericX W) = f (NT0180Geometry.genericX W) ∧
      e (NT0180Geometry.genericY W) = f (NT0180Geometry.genericY W) := Point.some.inj h
  have he : e.toRingHom = f.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (CR W))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change e (algebraMap F (FF W) c) = f (algebraMap F (FF W) c)
        rw [e.commutes,f.commutes]
      · exact hxy.left
    · exact hxy.right
  apply AlgHom.ext
  intro z
  exact congrArg (fun k : FF W →+* M => k z) he

variable (ι : FF W →ₐ[F] M)

abbrev imageAlgebra (S : IntermediateField F (FF W)) : Algebra S M :=
  (ι.toRingHom.comp S.val).toAlgebra

abbrev OverHom (S : IntermediateField F (FF W)) :=
  letI : Algebra S M := imageAlgebra W ι S
  FF W →ₐ[S] M

def embeddingRestrict (S : IntermediateField F (FF W)) (σ : OverHom W ι S) : FF W →ₐ[F] M := by
  letI : Algebra S M := imageAlgebra W ι S
  exact
    { toRingHom := σ.toRingHom
      commutes' := by
        intro c
        change σ (algebraMap S (FF W) ⟨algebraMap F (FF W) c,S.algebraMap_mem c⟩) = _
        rw [σ.commutes]
        exact ι.commutes c }

lemma embeddingRestrict_agrees (S : IntermediateField F (FF W)) (σ : OverHom W ι S)
    (z : FF W) (hz : z ∈ S) : embeddingRestrict W ι S σ z = ι z := by
  letI : Algebra S M := imageAlgebra W ι S
  change σ (algebraMap S (FF W) ⟨z,hz⟩) = _
  exact σ.commutes ⟨z,hz⟩

lemma embeddings_agree_lang (σ : OverHom W ι (langEmbedding W).fieldRange) :
    pointBaseMap W (embeddingRestrict W ι (langEmbedding W).fieldRange σ) (langPoint W).val =
      pointBaseMap W ι (langPoint W).val := by
  let S := (langEmbedding W).fieldRange
  have hLang : (langPoint W).val ∈ pointsOver W S := by
    rw [← oddEmbedding_generic W (langPoint W) (langPoint_height_pos W)]
    change Point.some _ _ _ ∈ pointsOver W S
    exact (some_mem_pointsOver W S _ _ _).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  cases hP : (langPoint W).val with
  | zero => rfl
  | some x y h =>
    rw [hP] at hLang
    obtain ⟨hx,hy⟩ := (some_mem_pointsOver W S x y h).mp hLang
    change Point.some _ _ _ = Point.some _ _ _
    rw [Point.some.injEq]
    exact ⟨embeddingRestrict_agrees W ι S σ x hx,embeddingRestrict_agrees W ι S σ y hy⟩

def embeddingToFixed (σ : OverHom W ι (langEmbedding W).fieldRange) :
    {P : (W.baseChange M).toAffine.Point //
      fieldPointMap W (FiniteField.frobeniusAlgHom F M) P = P} := by
  let φ := fieldPointMap W (FiniteField.frobeniusAlgHom F M)
  let Gσ := pointBaseMap W (embeddingRestrict W ι (langEmbedding W).fieldRange σ) (genericPoint W)
  let Gι := pointBaseMap W ι (genericPoint W)
  refine ⟨Gσ-Gι,?_⟩
  have hL : Gσ - φ Gσ = Gι - φ Gι := by
    simpa only [Gσ,Gι,φ,langExpression_map] using embeddings_agree_lang W ι σ
  rw [map_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm] using (sub_eq_sub_iff_add_eq_add.mp hL).symm

lemma embeddingToFixed_injective : Function.Injective (embeddingToFixed W ι) := by
  letI : Algebra (langEmbedding W).fieldRange M := imageAlgebra W ι (langEmbedding W).fieldRange
  intro σ τ h
  have he := congrArg Subtype.val h
  change pointBaseMap W (embeddingRestrict W ι (langEmbedding W).fieldRange σ) (genericPoint W) -
      pointBaseMap W ι (genericPoint W) =
    pointBaseMap W (embeddingRestrict W ι (langEmbedding W).fieldRange τ) (genericPoint W) -
      pointBaseMap W ι (genericPoint W) at he
  have he' := congrArg (fun P => P + pointBaseMap W ι (genericPoint W)) he
  simp only [sub_add_cancel] at he'
  have heq := algHom_ext_generic W _ _ he'
  apply AlgHom.ext
  intro z
  exact AlgHom.congr_fun heq z

include ι in
lemma lang_height_le_rational_card [IsAlgClosed M] :
    height W (langPoint W) ≤ Nat.card W.toAffine.Point := by
  let S := (langEmbedding W).fieldRange
  have hd : Module.finrank S (FF W) = height W (langPoint W) := oddEmbedding_degree W _ _
  letI : FiniteDimensional S (FF W) := Module.finite_of_finrank_pos
    (by rw [hd]; exact langPoint_height_pos W)
  letI : Algebra.IsSeparable S (FF W) := langEmbedding_isSeparable W
  letI : Algebra S M := imageAlgebra W ι S
  have hdim : Nat.card (OverHom W ι S) = height W (langPoint W) := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed S (FF W) M,
      Field.finSepDegree_eq_finrank_of_isSeparable,hd]
  have hfixed : Nat.card {P : (W.baseChange M).toAffine.Point //
      fieldPointMap W (FiniteField.frobeniusAlgHom F M) P = P} = Nat.card W.toAffine.Point := by
    exact point_fixed_card W (Algebra.ofId F M) (FiniteField.frobeniusAlgHom F M)
      (by intro z; exact finite_field_range (algebraMap F M) z)
  haveI : Finite W.toAffine.Point := by
    let enc : W.toAffine.Point → Option (F × F) := fun P => match P with
      | .zero => none
      | .some x y _ => some (x,y)
    apply Finite.of_injective enc
    intro P Q hh
    cases P <;> cases Q <;> simp_all [enc,Point.some.injEq]
  haveI : Finite {P : (W.baseChange M).toAffine.Point //
      fieldPointMap W (FiniteField.frobeniusAlgHom F M) P = P} :=
    by
      apply Nat.finite_of_card_ne_zero
      rw [hfixed]
      exact Nat.card_pos.ne'
  rw [← hdim,← hfixed]
  exact Nat.card_le_card_of_injective _ (embeddingToFixed_injective W ι)

/-- The unconditional degree/count identity for the genuine Lang map. -/
theorem lang_height_eq_rational_card : height W (langPoint W) = Nat.card W.toAffine.Point := by
  let M := AlgebraicClosure (FF W)
  letI : Algebra F M := ((algebraMap (FF W) M).comp (algebraMap F (FF W))).toAlgebra
  let ι : FF W →ₐ[F] M := { toRingHom := algebraMap (FF W) M,commutes' := fun _ => rfl }
  exact le_antisymm (lang_height_le_rational_card W ι) (rational_card_le_lang_height W)

/-- Hasse's actual squared discriminant bound, with the genuine finite-field
point count and no geometric-degree hypothesis. -/
theorem rational_hasse_discriminant :
    ((Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1)^2 ≤ 4*(Fintype.card F : ℤ) := by
  rw [← lang_height_eq_rational_card W]
  exact generic_hasse_discriminant W

end
end NT0180LangCounting

end

/-! Inlined proof component: NT0180CharacteristicHeight. -/
section

/-! Zero geometric height of the actual Frobenius characteristic expression. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180CharacteristicHeight
open Polynomial
open NT0180Negation NT0180GenericHeight NT0180PolynomialHeight NT0180KernelDegree NT0180LangCounting
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _

lemma quadratic_one : polynomialQuadraticHeight W 1 = 1 := by
  change (height W (polynomialAction W 1 (genericOddPoint W)) : ℤ) = 1
  rw [map_one,Module.End.one_apply,height_genericPoint]
  rfl

lemma quadratic_X : polynomialQuadraticHeight W X = Fintype.card F := by
  change (height W (polynomialAction W X (genericOddPoint W)) : ℤ) = Fintype.card F
  rw [polynomialAction_X]
  change (height W (frobeniusOdd W (genericOddPoint W)) : ℤ) = Fintype.card F
  rw [height_frobenius,height_genericPoint,mul_one]

lemma quadratic_one_sub_X : polynomialQuadraticHeight W (1-X) = Nat.card W.toAffine.Point := by
  change (height W (polynomialAction W (1-X) (genericOddPoint W)) : ℤ) = Nat.card W.toAffine.Point
  rw [map_sub,map_one,polynomialAction_X]
  change (height W (langPoint W) : ℤ) = Nat.card W.toAffine.Point
  rw [lang_height_eq_rational_card]

/-- The characteristic expression has actual geometric height zero. This is
not yet asserted as equality of the arbitrary authority endomorphism carrier. -/
theorem characteristic_height_zero :
    height W (polynomialPoint W (X^2 -
      ((Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point) • X +
        (Fintype.card F : ℤ) • (1 : ℤ[X]))) = 0 := by
  let Q := polynomialQuadraticHeight W
  let a : ℤ := Fintype.card F + 1 - Nat.card W.toAffine.Point
  let q : ℤ := Fintype.card F
  have h1 : Q 1 = 1 := quadratic_one W
  have hX : Q X = q := quadratic_X W
  have hsub (u v : ℤ[X]) : Q (u-v) = Q u + Q v - QuadraticMap.polar Q u v := by
    rw [sub_eq_add_neg,QuadraticMap.map_add (Q : ℤ[X] → ℤ),Q.map_neg,Q.polar_neg_right]
    ring
  have hp : QuadraticMap.polar Q X 1 = a := by
    have hh := hsub 1 X
    rw [quadratic_one_sub_X W,h1,hX,QuadraticMap.polar_comm] at hh
    dsimp [a,q] at *
    omega
  have hQmul (u v : ℤ[X]) : Q (u*v) = Q u * Q v := polynomialQuadraticHeight_mul W u v
  have hmul (u v w : ℤ[X]) :
      QuadraticMap.polar Q (u*v) (u*w) = Q u * QuadraticMap.polar Q v w := by
    simp only [QuadraticMap.polar,← mul_add,hQmul]
    ring
  have hxx : QuadraticMap.polar Q (X^2) X = q*a := by
    have hh := hmul X X 1
    simpa only [← pow_two,mul_one,hX,hp] using hh
  have hX2 : Q (X^2) = q^2 := by rw [pow_two,polynomialQuadraticHeight_mul,hX,pow_two]
  have hplus : Q (X+1) = q+1+a := by rw [QuadraticMap.map_add (Q : ℤ[X] → ℤ),hX,h1,hp]
  have hminus : Q (X-1) = q+1-a := by rw [hsub,hX,h1,hp]
  have htr : QuadraticMap.polar Q (X^2) 1 = a^2-2*q := by
    have hh := polynomialQuadraticHeight_mul W (X+1) (X-1)
    change Q ((X+1)*(X-1)) = Q (X+1)*Q (X-1) at hh
    have heq : (X+1)*(X-1) = (X^2-1 : ℤ[X]) := by ring
    rw [heq,hsub,hX2,h1,hplus,hminus] at hh
    nlinarith
  have hz : Q (X^2 - a • X + q • (1 : ℤ[X])) = 0 := by
    rw [QuadraticMap.map_add (Q : ℤ[X] → ℤ),hsub,Q.map_smul,Q.map_smul,h1]
    simp only [QuadraticMap.polar_smul_right,QuadraticMap.polar_sub_left,
      QuadraticMap.polar_smul_left,hxx,hX2,htr,hp,hX,smul_eq_mul]
    ring
  change (height W (polynomialPoint W (X^2-a•X+q•1)) : ℤ) = 0 at hz
  exact Int.natCast_inj.mp hz

end
end NT0180CharacteristicHeight

end

/-! Inlined proof component: NT0180GeneralPullback. -/
section

/-! Evaluation of the elliptic function field at any transcendental point in
any field extension. This permits geometric constants and coefficient extension. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GeneralPullback
open WeierstrassCurve WeierstrassCurve.Affine Polynomial NT0180Negation NT0180GenericPullback
open scoped Polynomial.Bivariate Classical
noncomputable section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
variable {M : Type*} [Field M] [Algebra F M]

def coordinateEval (x y : M) (hxy : (W.baseChange M).toAffine.Equation x y) : CR W →+* M :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap F M) x) y (by
    rw [WeierstrassCurve.Affine.Equation] at hxy
    simpa [Polynomial.eval₂_eval₂RingHom_apply,WeierstrassCurve.Affine.map_polynomial] using hxy)

lemma coordinateEval_polynomial (x y : M) (hxy : (W.baseChange M).toAffine.Equation x y) (p : F[X]) :
    coordinateEval W x y hxy (algebraMap F[X] (CR W) p) = Polynomial.aeval x p := by
  change coordinateEval W x y hxy (CoordinateRing.mk W.toAffine (C p)) = _
  simp [coordinateEval,Polynomial.aeval_def]

lemma coordinateEval_injective (x y : M) (hxy : (W.baseChange M).toAffine.Equation x y)
    (hx : Transcendental F x) : Function.Injective (coordinateEval W x y hxy) := by
  let f := coordinateEval W x y hxy
  have hxinj : Function.Injective (Polynomial.aeval x) := transcendental_iff_injective.mp hx
  intro a b hab
  apply sub_eq_zero.mp
  by_contra hn
  have hg : f (a-b) = 0 := by simpa only [map_sub,sub_eq_zero] using hab
  have hnorm : Algebra.norm F[X] (a-b) ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).mpr hn
  apply hnorm
  apply hxinj
  rw [map_zero,← coordinateEval_polynomial W x y hxy,
    norm_eq_mul_negCR,map_mul,hg,zero_mul]

def pointEmbedding (x y : M) (h : (W.baseChange M).toAffine.Equation x y)
    (hx : Transcendental F x) : FF W →ₐ[F] M where
  toRingHom := IsFractionRing.lift (coordinateEval_injective W x y h hx)
  commutes' c := by
    change (IsFractionRing.lift (coordinateEval_injective W x y h hx))
      (algebraMap F (FF W) c) = _
    rw [IsScalarTower.algebraMap_apply F (CR W) (FF W),IsFractionRing.lift_algebraMap]
    change coordinateEval W x y h (CoordinateRing.mk W.toAffine (C (C c))) = _
    simp [coordinateEval]

theorem pointEmbedding_x (x y : M) (h : (W.baseChange M).toAffine.Equation x y)
    (hx : Transcendental F x) : pointEmbedding W x y h hx (NT0180Geometry.genericX W) = x := by
  change (IsFractionRing.lift (coordinateEval_injective W x y h hx))
    (algebraMap (CR W) (FF W) (CoordinateRing.mk W.toAffine (C X))) = x
  rw [IsFractionRing.lift_algebraMap]
  simp [coordinateEval]

theorem pointEmbedding_y (x y : M) (h : (W.baseChange M).toAffine.Equation x y)
    (hx : Transcendental F x) : pointEmbedding W x y h hx (NT0180Geometry.genericY W) = y := by
  change (IsFractionRing.lift (coordinateEval_injective W x y h hx))
    (algebraMap (CR W) (FF W) (CoordinateRing.mk W.toAffine X)) = y
  rw [IsFractionRing.lift_algebraMap]
  simp [coordinateEval]

end
end NT0180GeneralPullback

end

/-! Inlined proof component: NT0180GeneralTranslations. -/
section

/-! Genuine translations of the generic point and the induced function-field
embeddings. This supplies the automorphisms needed for a kernel-degree bound. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GeneralTranslations
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180GenericPullback NT0180GeneralPullback
open LeanNTBench.EllipticCurve
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : DecidableEq (algebraicClosure F (FF W)) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

theorem genericEquation :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (NT0180Geometry.genericX W) (NT0180Geometry.genericY W) := by
  have hh :
      (Polynomial.evalEvalRingHom (NT0180Geometry.genericX W) (NT0180Geometry.genericY W)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F W.toAffine.FunctionField))) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
        (CoordinateRing.mk W.toAffine) := by
    ext <;> simp [NT0180Geometry.genericX, NT0180Geometry.genericY, AdjoinRoot.mk_C]
    rfl
  rw [WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.map_polynomial]
  change ((Polynomial.evalEvalRingHom (NT0180Geometry.genericX W) (NT0180Geometry.genericY W)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap F W.toAffine.FunctionField))))
      W.toAffine.polynomial = 0
  rw [hh, RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]


def genericPoint : CurvePoint W := .some (NT0180Geometry.genericX W) (NT0180Geometry.genericY W)
  (Affine.equation_iff_nonsingular.mp (genericEquation W))

def pointBaseMap {A L M : Type*} [Field A] [Field L] [Field M]
    [Algebra A L] [Algebra A M] (V : WeierstrassCurve A) (e : L →ₐ[A] M) :
    (V.baseChange L).toAffine.Point →+ (V.baseChange M).toAffine.Point :=
  Point.map (W' := V) (S := A) e

def algebraicPoints : AddSubgroup (CurvePoint W) :=
  (pointBaseMap W (algebraicClosure F (FF W)).val).range

lemma some_mem_algebraicPoints (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) :
    Point.some x y h ∈ algebraicPoints W ↔ IsAlgebraic F x ∧ IsAlgebraic F y := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero => contradiction
    | some a b hab =>
      have hcoords := Point.some.inj hP
      exact ⟨hcoords.left ▸ (mem_algebraicClosure_iff.mp a.property),
        hcoords.right ▸ (mem_algebraicClosure_iff.mp b.property)⟩
  · rintro ⟨hx,hy⟩
    let a : algebraicClosure F (FF W) := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
    let b : algebraicClosure F (FF W) := ⟨y,mem_algebraicClosure_iff.mpr hy⟩
    have hab : (W.baseChange (algebraicClosure F (FF W))).toAffine.Nonsingular a b :=
      (W.toAffine.baseChange_nonsingular a b (algebraicClosure F (FF W)).val.injective).mp h
    exact ⟨Point.some a b hab,rfl⟩

/-- On a Weierstrass equation an algebraic x-coordinate forces y algebraic. -/
lemma algebraic_y_of_x (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Equation x y) (hx : IsAlgebraic F x) :
    IsAlgebraic F y := by
  let A := algebraicClosure F (FF W)
  let xA : A := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let a1 : A := algebraMap F A W.a₁
  let a2 : A := algebraMap F A W.a₂
  let a3 : A := algebraMap F A W.a₃
  let a4 : A := algebraMap F A W.a₄
  let a6 : A := algebraMap F A W.a₆
  let p : A[X] := X^2 + (C (a1*xA+a3)*X - C (xA^3+a2*xA^2+a4*xA+a6))
  have hm : p.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have he : aeval y p = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [p,map_add,map_pow,map_sub,map_mul,aeval_X,aeval_C]
    change y^2 + (((algebraMap F (FF W) W.a₁)*x + algebraMap F (FF W) W.a₃)*y -
      (x^3+(algebraMap F (FF W) W.a₂)*x^2+algebraMap F (FF W) W.a₄*x+
        algebraMap F (FF W) W.a₆)) = 0
    change y^2 + algebraMap F (FF W) W.a₁*x*y + algebraMap F (FF W) W.a₃*y =
      x^3+algebraMap F (FF W) W.a₂*x^2+algebraMap F (FF W) W.a₄*x+
        algebraMap F (FF W) W.a₆ at h
    linear_combination h
  exact (show IsIntegral A y from ⟨p,hm,he⟩).isAlgebraic.restrictScalars F

lemma generic_not_algebraic : genericPoint W ∉ algebraicPoints W := by
  intro h
  have hx := ((some_mem_algebraicPoints W _ _ _).mp h).left
  apply NT0190CharP.transcendental_generic_x W
  convert hx using 1
  rw [← RatFunc.algebraMap_X,← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (FF W),
    IsScalarTower.algebraMap_apply F[X] (CR W) (FF W)]
  rfl

lemma constant_mem_algebraicPoints (T : W.toAffine.Point) :
    pointBaseMap W (Algebra.ofId F (FF W)) T ∈ algebraicPoints W := by
  cases T with
  | zero => exact (algebraicPoints W).zero_mem
  | some x y h =>
    apply (some_mem_algebraicPoints W _ _ _).mpr
    exact ⟨isAlgebraic_algebraMap x,isAlgebraic_algebraMap y⟩

lemma generic_add_constant_not_algebraic (T : W.toAffine.Point) :
    genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T ∉ algebraicPoints W := by
  intro h
  apply generic_not_algebraic W
  simpa using (algebraicPoints W).sub_mem h (constant_mem_algebraicPoints W T)

lemma generic_add_constant_ne_zero (T : W.toAffine.Point) :
    genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T ≠ 0 := by
  intro h
  exact generic_add_constant_not_algebraic W T (h ▸ (algebraicPoints W).zero_mem)

lemma generic_add_constant_transcendental (T : W.toAffine.Point) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y)
    (hP : genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T = Point.some x y h) :
    Transcendental F x := by
  intro hx
  apply generic_add_constant_not_algebraic W T
  rw [hP]
  exact (some_mem_algebraicPoints W x y h).mpr ⟨hx,algebraic_y_of_x W x y h.left hx⟩


lemma pointEmbedding_y (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental F x) : pointEmbedding W x y h hx (NT0180Geometry.genericY W) = y := by
  exact NT0180GeneralPullback.pointEmbedding_y W x y h hx

lemma pointEmbedding_generic (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) (hx : Transcendental F x) :
    fieldPointMap W (pointEmbedding W x y h.left hx) (genericPoint W) = Point.some x y h := by
  change Point.some _ _ _ = Point.some x y h
  rw [Point.some.injEq]
  exact ⟨pointEmbedding_x W x y h.left hx,pointEmbedding_y W x y h.left hx⟩

def translationEmbedding (T : W.toAffine.Point) : FF W →ₐ[F] FF W :=
  match hP : genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T with
  | .zero => False.elim (generic_add_constant_ne_zero W T hP)
  | .some x y h => pointEmbedding W x y h.left (generic_add_constant_transcendental W T x y h hP)

lemma translationEmbedding_generic (T : W.toAffine.Point) :
    fieldPointMap W (translationEmbedding W T) (genericPoint W) =
      genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T := by
  unfold translationEmbedding
  split
  · contradiction
  · rename_i x y h hP
    exact (pointEmbedding_generic W x y h _).trans hP.symm

lemma fieldPointMap_constant (e : FF W →ₐ[F] FF W) (T : W.toAffine.Point) :
    fieldPointMap W e (pointBaseMap W (Algebra.ofId F (FF W)) T) =
      pointBaseMap W (Algebra.ofId F (FF W)) T := by
  cases T with
  | zero => rfl
  | some x y h =>
    change Point.some (e (algebraMap F (FF W) x)) (e (algebraMap F (FF W) y)) _ =
      Point.some (algebraMap F (FF W) x) (algebraMap F (FF W) y) _
    rw [Point.some.injEq]
    exact ⟨e.commutes x,e.commutes y⟩

lemma algHom_ext_generic (e f : FF W →ₐ[F] FF W)
    (h : fieldPointMap W e (genericPoint W) = fieldPointMap W f (genericPoint W)) : e = f := by
  have hxy : e (NT0180Geometry.genericX W) = f (NT0180Geometry.genericX W) ∧
      e (NT0180Geometry.genericY W) = f (NT0180Geometry.genericY W) :=
    Point.some.inj h
  have he : e.toRingHom = f.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (CR W))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change e (algebraMap F (FF W) c) = f (algebraMap F (FF W) c)
        rw [e.commutes,f.commutes]
      · exact hxy.left
    · exact hxy.right
  apply AlgHom.ext
  intro z
  exact congrArg (fun k : FF W →+* FF W => k z) he

lemma translationEmbedding_comp_neg (T : W.toAffine.Point) :
    (translationEmbedding W T).comp (translationEmbedding W (-T)) = AlgHom.id F (FF W) := by
  apply algHom_ext_generic W
  rw [← fieldPointMap_comp,translationEmbedding_generic,map_add,
    translationEmbedding_generic,fieldPointMap_constant]
  change (genericPoint W + pointBaseMap W (Algebra.ofId F (FF W)) T) +
    pointBaseMap W (Algebra.ofId F (FF W)) (-T) = genericPoint W
  have hn : pointBaseMap W (Algebra.ofId F (FF W)) (-T) =
      -(pointBaseMap W (Algebra.ofId F (FF W)) T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      change Point.some _ _ _ = Point.some _ _ _
      rw [Point.some.injEq]
      constructor
      · rfl
      · change algebraMap F (FF W) (-y-W.a₁*x-W.a₃) =
          -(algebraMap F (FF W) y)-algebraMap F (FF W) W.a₁*algebraMap F (FF W) x-
            algebraMap F (FF W) W.a₃
        simp
  rw [hn,add_neg_cancel_right]

def translationEquiv (T : W.toAffine.Point) : FF W ≃ₐ[F] FF W :=
  AlgEquiv.ofAlgHom (translationEmbedding W T) (translationEmbedding W (-T))
    (translationEmbedding_comp_neg W T)
    (by simpa only [neg_neg] using translationEmbedding_comp_neg W (-T))

lemma translationEmbedding_injective : Function.Injective (translationEmbedding W) := by
  intro T U h
  have hh := congrArg (fun e => fieldPointMap W e (genericPoint W)) h
  dsimp only at hh
  rw [translationEmbedding_generic,translationEmbedding_generic] at hh
  exact Point.map_injective (Algebra.ofId F (FF W)) (add_left_cancel hh)

end
end NT0180GeneralTranslations

end

/-! Inlined proof component: NT0180CoefficientChange. -/
section

/-! Actual coefficient extension on elliptic function fields and generic points. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180CoefficientChange
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180GeneralPullback
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) [W.IsElliptic]

abbrev baseCurve := W.baseChange K
abbrev baseFF := FF (baseCurve (K := K) W)

instance coefficientAlgebra : Algebra F (baseFF (K := K) W) :=
  ((algebraMap K (baseFF (K := K) W)).comp (algebraMap F K)).toAlgebra

local instance : SMul F (baseFF (K := K) W) :=
  (inferInstance : Algebra F (baseFF (K := K) W)).toSMul
local instance : SMul K (baseFF (K := K) W) :=
  (inferInstance : Algebra K (baseFF (K := K) W)).toSMul
instance coefficientTower : IsScalarTower F K (baseFF (K := K) W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := K) (A := baseFF (K := K) W) rfl
local instance : DecidableEq (baseFF (K := K) W) := Classical.decEq _

lemma genericX_ratFunc : NT0180Geometry.genericX (baseCurve (K := K) W) =
    algebraMap (RatFunc K) (baseFF (K := K) W) RatFunc.X := by
  rw [← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (baseFF (K := K) W),
    IsScalarTower.algebraMap_apply K[X] (CR (baseCurve (K := K) W)) (baseFF (K := K) W)]
  rfl

lemma genericX_transcendental : Transcendental F (NT0180Geometry.genericX (baseCurve (K := K) W)) := by
  apply Transcendental.of_tower_top F (L := K)
  rw [genericX_ratFunc W]
  exact NT0190CharP.transcendental_generic_x (baseCurve (K := K) W)

lemma base_generic_equation :
    (W.baseChange (baseFF (K := K) W)).toAffine.Equation
      (NT0180Geometry.genericX (baseCurve (K := K) W))
      (NT0180Geometry.genericY (baseCurve (K := K) W)) := by
  exact NT0180GeneralTranslations.genericEquation (baseCurve (K := K) W)

def coefficientEmbedding : FF W →ₐ[F] baseFF (K := K) W :=
  pointEmbedding W _ _ (base_generic_equation (K := K) W) (genericX_transcendental (K := K) W)

lemma coefficientEmbedding_x : coefficientEmbedding (K := K) W (NT0180Geometry.genericX W) =
    NT0180Geometry.genericX (baseCurve (K := K) W) := pointEmbedding_x W _ _ _ _

lemma coefficientEmbedding_y : coefficientEmbedding (K := K) W (NT0180Geometry.genericY W) =
    NT0180Geometry.genericY (baseCurve (K := K) W) := pointEmbedding_y W _ _ _ _

lemma coefficientEmbedding_generic :
    NT0180GeneralTranslations.pointBaseMap W (coefficientEmbedding (K := K) W)
      (NT0180GeneralTranslations.genericPoint W) =
        NT0180GeneralTranslations.genericPoint (baseCurve (K := K) W) := by
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  exact ⟨coefficientEmbedding_x W,coefficientEmbedding_y W⟩

lemma algClosed_constant [IsAlgClosed K] (z : baseFF (K := K) W) (hz : IsAlgebraic K z) :
    ∃ c : K, algebraMap K (baseFF (K := K) W) c = z := by
  have hc : z ∈ algebraicClosure K (baseFF (K := K) W) := mem_algebraicClosure_iff.mpr hz
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K (baseFF (K := K) W))] at hc
  exact IntermediateField.mem_bot.mp hc

end
end NT0180CoefficientChange

end

/-! Inlined proof component: NT0180GeometricPolynomial. -/
section

/-! Frobenius polynomials on genuine points over arbitrary extensions,
with functoriality under field embeddings. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GeometricPolynomial
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180PolynomialHeight
open NT0180Translations
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
variable (M : Type*) [Field M] [Algebra F M]
local instance : DecidableEq M := Classical.decEq _

def geometricAction : ℤ[X] →+* Module.End ℤ ((W.baseChange M).toAffine.Point) :=
  Polynomial.eval₂RingHom' (Int.castRingHom _)
    (fieldPointMap W (FiniteField.frobeniusAlgHom F M)).toIntLinearMap
    (fun z => Int.cast_commute z _)

@[simp] lemma geometricAction_C (z : ℤ) : geometricAction W M (C z) = z := by
  simp [geometricAction,Polynomial.eval₂RingHom']

@[simp] lemma geometricAction_X : geometricAction W M X =
    (fieldPointMap W (FiniteField.frobeniusAlgHom F M)).toIntLinearMap := by
  simp [geometricAction,Polynomial.eval₂RingHom']

variable {M} {N : Type*} [Field N] [Algebra F N]
local instance : DecidableEq N := Classical.decEq _

lemma frobenius_natural (e : M →ₐ[F] N) (P : (W.baseChange M).toAffine.Point) :
    pointBaseMap W e (fieldPointMap W (FiniteField.frobeniusAlgHom F M) P) =
      fieldPointMap W (FiniteField.frobeniusAlgHom F N) (pointBaseMap W e P) := by
  have he : e.comp (FiniteField.frobeniusAlgHom F M) =
      (FiniteField.frobeniusAlgHom F N).comp e := by
    apply AlgHom.ext
    intro z
    exact map_pow e z (Fintype.card F)
  change Point.map e (Point.map (FiniteField.frobeniusAlgHom F M) P) =
    Point.map (FiniteField.frobeniusAlgHom F N) (Point.map e P)
  rw [Point.map_map,he,Point.map_map]

lemma geometricAction_natural (e : M →ₐ[F] N) (f : ℤ[X]) (P : (W.baseChange M).toAffine.Point) :
    pointBaseMap W e (geometricAction W M f P) = geometricAction W N f (pointBaseMap W e P) := by
  induction f using Polynomial.induction_on with
  | C z => simp
  | add f g hf hg => simpa using congrArg₂ (fun R S : (W.baseChange N).toAffine.Point => R+S) hf hg
  | monomial n z ih =>
    have hp : C z * X^(n+1) = X*(C z*X^n) := by ring
    rw [hp,map_mul (geometricAction W M) X (C z*X^n),
      map_mul (geometricAction W N) X (C z*X^n),geometricAction_X,geometricAction_X]
    change pointBaseMap W e
      (fieldPointMap W (FiniteField.frobeniusAlgHom F M) (geometricAction W M (C z*X^n) P)) =
      fieldPointMap W (FiniteField.frobeniusAlgHom F N)
        (geometricAction W N (C z*X^n) (pointBaseMap W e P))
    rw [frobenius_natural,ih]

local instance : DecidableEq (FF W) := Classical.decEq _
lemma geometricAction_odd (f : ℤ[X]) (P : oddPoints W) :
    geometricAction W (FF W) f P.val = ((polynomialAction W f) P).val := by
  induction f using Polynomial.induction_on with
  | C z => simp
  | add f g hf hg => simpa using congrArg₂ (fun R S : CurvePoint W => R+S) hf hg
  | monomial n z ih =>
    have hp : C z * X^(n+1) = X*(C z*X^n) := by ring
    rw [hp,map_mul (geometricAction W (FF W)) X (C z*X^n),
      map_mul (polynomialAction W) X (C z*X^n),geometricAction_X,polynomialAction_X]
    change NT0180Geometry.frobeniusHom W (geometricAction W (FF W) (C z*X^n) P.val) =
      NT0180Geometry.frobeniusHom W (((polynomialAction W (C z*X^n)) P).val)
    rw [ih]

lemma geometricAction_generic (f : ℤ[X]) :
    geometricAction W (FF W) f (NT0180GenericHeight.genericPoint W) = (polynomialPoint W f).val :=
  geometricAction_odd W f (genericOddPoint W)

end
end NT0180GeometricPolynomial

end

/-! Inlined proof component: NT0180GenericToGeometric. -/
section

/-! Transfer a zero generic Frobenius-polynomial height to an actual identity
on every geometric point. Translation of the generic point eliminates
constant images, so no specialization or extension at infinity is assumed. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180GenericToGeometric
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180HeightPullback NT0180PolynomialHeight
open NT0180Translations NT0180GeometricPolynomial NT0180CoefficientChange
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : SMul F (FF W) := (inferInstance : Algebra F (FF W)).toSMul
local instance : IsScalarTower F F (FF W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := FF W) rfl

lemma height_zero_x_algebraic (P : oddPoints W) (h0 : height W P = 0) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y) (hP : P.val = Point.some x y h) :
    IsAlgebraic F x := by
  have hxfix : negFF W x = x := by simpa [hP,Point.xRep] using fixed_xRep W P 0
  obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hxfix
  have hh := height_affine_ratFunc W P x y h hP r hr
  rw [h0] at hh
  obtain ⟨c,hc⟩ := (RatFunc.eq_C_iff r).mpr (by omega)
  rw [hc] at hr
  have hrc : algebraMap (RatFunc F) (FF W) (RatFunc.C c) = algebraMap F (FF W) c :=
    (rationalEmbedding W).commutes c
  have hxc : algebraMap F (FF W) c = x := hrc.symm.trans hr
  exact hxc ▸ isAlgebraic_algebraMap c

variable {K : Type*} [Field K] [Algebra F K] [IsAlgClosed K]
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq (baseFF (K := K) W) := Classical.decEq _
local instance : SMul F (baseFF (K := K) W) := (inferInstance : Algebra F (baseFF (K := K) W)).toSMul
local instance : SMul K (baseFF (K := K) W) := (inferInstance : Algebra K (baseFF (K := K) W)).toSMul
local instance : IsScalarTower F F (baseFF (K := K) W) :=
  IsScalarTower.of_algebraMap_eq' (R := F) (S := F) (A := baseFF (K := K) W) rfl
local instance : IsScalarTower K K (baseFF (K := K) W) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := K) (A := baseFF (K := K) W) rfl

lemma height_zero_constant_after_baseChange (P : oddPoints W) (h0 : height W P = 0) :
    ∃ T : (W.baseChange K).toAffine.Point,
      pointBaseMap W (coefficientEmbedding (K := K) W) P.val =
        NT0180GeneralTranslations.pointBaseMap (baseCurve (K := K) W)
          (Algebra.ofId K (baseFF (K := K) W)) T := by
  let ι := coefficientEmbedding (K := K) W
  cases hP : P.val with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have hx := height_zero_x_algebraic W P h0 x y h hP
    have hy := algebraic_y_of_x W x y h.left hx
    have hxi : IsAlgebraic F (ι x) := (isAlgebraic_algHom_iff ι ι.injective).mpr hx
    have hyi : IsAlgebraic F (ι y) := (isAlgebraic_algHom_iff ι ι.injective).mpr hy
    obtain ⟨c,hc⟩ := algClosed_constant W (ι x) (hxi.tower_top K)
    obtain ⟨d,hd⟩ := algClosed_constant W (ι y) (hyi.tower_top K)
    have hnsM : (W.baseChange (baseFF (K := K) W)).toAffine.Nonsingular (ι x) (ι y) :=
      (W.toAffine.baseChange_nonsingular x y ι.injective).mpr h
    have hnsK : (W.baseChange K).toAffine.Nonsingular c d := by
      apply ((baseCurve (K := K) W).toAffine.baseChange_nonsingular c d
        (Algebra.ofId K (baseFF (K := K) W)).injective).mp
      change (W.baseChange (baseFF (K := K) W)).toAffine.Nonsingular
        (algebraMap K (baseFF (K := K) W) c) (algebraMap K (baseFF (K := K) W) d)
      rw [hc,hd]
      exact hnsM
    refine ⟨Point.some c d hnsK,?_⟩
    change Point.some _ _ _ = Point.some _ _ _
    rw [Point.some.injEq]
    exact ⟨hc.symm,hd.symm⟩

/-- An actual zero-height generic Frobenius polynomial vanishes on all points
over every algebraically closed extension, even a transcendental extension. -/
theorem height_zero_geometric_action (f : ℤ[X]) (h0 : height W (polynomialPoint W f) = 0)
    (P : (W.baseChange K).toAffine.Point) : geometricAction W K f P = 0 := by
  let L := baseFF (K := K) W
  let V := baseCurve (K := K) W
  let ι := coefficientEmbedding (K := K) W
  let G : (W.baseChange L).toAffine.Point := NT0180GeneralTranslations.genericPoint V
  let const : (W.baseChange K).toAffine.Point → (W.baseChange L).toAffine.Point :=
    fun T => NT0180GeneralTranslations.pointBaseMap V (Algebra.ofId K L) T
  let τK := NT0180GeneralTranslations.translationEmbedding V P
  let τ : L →ₐ[F] L :=
    { toRingHom := τK.toRingHom
      commutes' := by
        intro c
        change τK (algebraMap K L (algebraMap F K c)) = algebraMap K L (algebraMap F K c)
        exact τK.commutes _ }
  have hG : pointBaseMap W ι (NT0180GenericHeight.genericPoint W) = G :=
    coefficientEmbedding_generic W
  obtain ⟨T,hT⟩ := height_zero_constant_after_baseChange (K := K) W (polynomialPoint W f) h0
  have hconst : geometricAction W L f G = const T := by
    have hh := geometricAction_natural W ι f (NT0180GenericHeight.genericPoint W)
    rw [geometricAction_generic,hG] at hh
    exact hh.symm.trans hT
  have hτG : fieldPointMap W τ G = G + const P :=
    NT0180GeneralTranslations.translationEmbedding_generic V P
  have hτconst : fieldPointMap W τ (const T) = const T := by
    cases T with
    | zero => rfl
    | some x y h =>
      change Point.some (τK (algebraMap K L x)) (τK (algebraMap K L y)) _ =
        Point.some (algebraMap K L x) (algebraMap K L y) _
      rw [Point.some.injEq]
      exact ⟨τK.commutes x,τK.commutes y⟩
  have hact : geometricAction W L f (G+const P) = geometricAction W L f G := by
    have hh := geometricAction_natural W τ f G
    change fieldPointMap W τ (geometricAction W L f G) = geometricAction W L f (fieldPointMap W τ G) at hh
    rw [hconst,hτconst,hτG] at hh
    exact hh.symm.trans hconst.symm
  rw [LinearMap.map_add] at hact
  have hzero : geometricAction W L f (const P) = 0 :=
    add_left_cancel (hact.trans (add_zero _).symm)
  let κ : K →ₐ[F] L := {toRingHom := algebraMap K L,commutes' := fun _ => rfl}
  have hκ : pointBaseMap W κ P = const P := by
    cases P <;> rfl
  have hh := geometricAction_natural W κ f P
  rw [hκ,hzero] at hh
  apply Point.map_injective κ
  exact hh.trans (map_zero _).symm

end
end NT0180GenericToGeometric

end

/-! Inlined proof component: NT0180CharacteristicEquation. -/
section

/-! The characteristic equation under the exact faithful authority action. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
namespace GTM106Arith_Ch5_P142.GTM106.NumberTheoryBenchmark.Ch5
open WeierstrassCurve Polynomial
open NT0180GenericHeight NT0180GeometricPolynomial NT0180GenericToGeometric
open scoped Classical
noncomputable section

lemma qpowAlgHom_eq_frobenius {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (p k : ℕ) [ExpChar K p] (hpk : Fintype.card F = p^k) :
    qpowAlgHom F K p k hpk = FiniteField.frobeniusAlgHom F K := by
  apply AlgHom.ext
  intro z
  exact NT0180.qpowAlgHom_apply F K p k hpk z

/-- Genuine Frobenius satisfies the characteristic equation on every point. -/
theorem geometric_characteristic {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : (W.baseChange K).toAffine.Point) :
    let φ := fieldPointMap W (FiniteField.frobeniusAlgHom F K)
    φ (φ P) - ((Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point) • φ P +
      (Fintype.card F : ℤ) • P = 0 := by
  have hh := height_zero_geometric_action W
    (X^2 - ((Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point) • X +
      (Fintype.card F : ℤ) • (1 : ℤ[X]))
    (NT0180CharacteristicHeight.characteristic_height_zero W) P
  simpa only [map_add,map_sub,map_pow,map_zsmul,map_one,map_mul,geometricAction_X,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    pow_two,Module.End.mul_apply,Module.End.one_apply] using hh

/-- No law of the arbitrary `EndRing.deg` is used here. -/
theorem authority_characteristic (q : ℕ) {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (E : EndRing F W) (Φ : FrobData q W E) (a : ℤ)
    (ha : a = (q:ℤ)+1-Nat.card W.toAffine.Point) :
    Φ.frob^2 - (a:E.carrier)*Φ.frob + (q:E.carrier) = 0 := by
  letI := Φ.field
  letI := Φ.algebra
  letI := Φ.algClosed
  letI := Φ.expChar
  apply Φ.act_inj
  rw [map_add,map_sub,map_pow,map_mul,map_intCast,map_natCast,map_zero,Φ.frob_spec]
  apply AddMonoidHom.ext
  intro P
  have hh := geometric_characteristic W P
  change (frobeniusPoint F W Φ.K Φ.p Φ.k Φ.hpk)
      ((frobeniusPoint F W Φ.K Φ.p Φ.k Φ.hpk) P) -
      a • (frobeniusPoint F W Φ.K Φ.p Φ.k Φ.hpk) P + q • P = 0
  simpa only [frobeniusPoint,fieldPointMap,qpowAlgHom_eq_frobenius,ha,← hq] using hh

end
end GTM106Arith_Ch5_P142.GTM106.NumberTheoryBenchmark.Ch5

end

/-! Inlined proof component: NT0180HeightBaseChange. -/
section

/-! Primitive rational-coordinate heights are unchanged by coefficient extension. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180HeightBaseChange
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180PolynomialHeight
open NT0180Translations NT0180CoefficientChange NT0180GeometricPolynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : DecidableEq (baseFF (K := K) W) := Classical.decEq _
local instance : SMul F (baseFF (K := K) W) := (inferInstance : Algebra F (baseFF (K := K) W)).toSMul
local instance : SMul K (baseFF (K := K) W) := (inferInstance : Algebra K (baseFF (K := K) W)).toSMul

lemma polynomial_compat (p : F[X]) :
    coefficientEmbedding (K := K) W (algebraMap F[X] (FF W) p) =
      algebraMap K[X] (baseFF (K := K) W) (p.map (algebraMap F K)) := by
  let lhs : F[X] →+* baseFF (K := K) W :=
    (coefficientEmbedding (K := K) W).toRingHom.comp (algebraMap F[X] (FF W))
  let rhs : F[X] →+* baseFF (K := K) W :=
    (algebraMap K[X] (baseFF (K := K) W)).comp (Polynomial.mapRingHom (algebraMap F K))
  have he : lhs = rhs := by
    apply Polynomial.ringHom_ext
    · intro c
      dsimp [lhs,rhs]
      simp only [Polynomial.map_C]
      have hF : algebraMap F[X] (FF W) (C c) = algebraMap F (FF W) c := by
        rfl
      have hK : algebraMap K[X] (baseFF (K := K) W) (C (algebraMap F K c)) =
          algebraMap F (baseFF (K := K) W) c := by
        rfl
      rw [hF,hK]
      exact (coefficientEmbedding (K := K) W).commutes c
    · dsimp [lhs,rhs]
      simp only [Polynomial.map_X]
      exact coefficientEmbedding_x W
  exact DFunLike.congr_fun he p

lemma xRep_baseMap (P : CurvePoint W) (i : Fin 2) :
    (pointBaseMap W (coefficientEmbedding (K := K) W) P).xRep i =
      coefficientEmbedding (K := K) W (P.xRep i) := by
  cases P with
  | zero => change (0 : CurvePoint (baseCurve (K := K) W)).xRep i = _
            fin_cases i <;> simp [Point.xRep]
  | some x y h => fin_cases i <;> simp [Point.xRep,pointBaseMap,Point.map_some]

variable [Fintype K]

/-- No cancellation or extra geometric assumption is needed: a primitive pair
remains primitive over the extended field, and its polynomial degrees agree. -/
theorem height_baseChange (P : oddPoints W) (Q : oddPoints (baseCurve (K := K) W))
    (hPQ : pointBaseMap W (coefficientEmbedding (K := K) W) P.val = Q.val) :
    height W P = height (baseCurve (K := K) W) Q := by
  let p := xRepData W P
  let d : XRepData (baseCurve (K := K) W) Q.val :=
    { pair := fun i => (p.pair i).map (algebraMap F K)
      coprime := p.coprime.map (Polynomial.mapRingHom (algebraMap F K))
      scale := coefficientEmbedding (K := K) W p.scale
      scale_ne := (map_ne_zero_iff _ (coefficientEmbedding (K := K) W).injective).mpr p.scale_ne
      formula := by
        intro i
        rw [← polynomial_compat W,p.formula,map_mul,← xRep_baseMap W,hPQ]
        rfl }
  rw [height_eq_data W P p,height_eq_data _ Q d,height_fin_two,height_fin_two]
  change max (p.pair 0).natDegree (p.pair 1).natDegree =
    max ((p.pair 0).map (algebraMap F K)).natDegree ((p.pair 1).map (algebraMap F K)).natDegree
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective,
    Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

end
end NT0180HeightBaseChange

end

/-! Inlined proof component: NT0180ExtensionCounts. -/
section

/-! The genuine height/count identity over every finite extension. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180ExtensionCounts
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open NT0180Negation NT0180GenericHeight NT0180PolynomialHeight
open NT0180Translations NT0180CoefficientChange NT0180GeometricPolynomial
open NT0180HeightBaseChange NT0180KernelDegree NT0180LangCounting
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]

lemma frobeniusAlgHom_pow_apply {M : Type*} [Field M] [Algebra F M] (n : ℕ) (z : M) :
    (FiniteField.frobeniusAlgHom F M ^ n) z = z ^ (Fintype.card F ^ n) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ',AlgHom.mul_apply,FiniteField.frobeniusAlgHom_apply,hn,← pow_mul,pow_succ]

lemma geometricAction_pow {M : Type*} [Field M] [Algebra F M] (n : ℕ)
    (P : (W.baseChange M).toAffine.Point) :
    geometricAction W M (X^n) P =
      fieldPointMap W (FiniteField.frobeniusAlgHom F M ^ n) P := by
  induction n generalizing P with
  | zero => simp only [pow_zero,map_one,Module.End.one_apply]
            exact (Point.map_id P).symm
  | succ n hn =>
    rw [pow_succ,map_mul,geometricAction_X,Module.End.mul_apply,hn]
    exact Point.map_map _ _ P

variable {K : Type*} [Field K] [Fintype K] [Algebra F K]
local instance : DecidableEq (FF W) := Classical.decEq _
local instance : DecidableEq (baseFF (K := K) W) := Classical.decEq _
local instance : SMul F (baseFF (K := K) W) := (inferInstance : Algebra F (baseFF (K := K) W)).toSMul
local instance : SMul K (baseFF (K := K) W) := (inferInstance : Algebra K (baseFF (K := K) W)).toSMul

lemma lang_baseChange (n : ℕ) (hcard : Fintype.card K = Fintype.card F ^ n) :
    pointBaseMap W (coefficientEmbedding (K := K) W) (polynomialPoint W (1-X^n)).val =
      (langPoint (baseCurve (K := K) W)).val := by
  have hh := geometricAction_natural W (coefficientEmbedding (K := K) W) (1-X^n)
    (NT0180GenericHeight.genericPoint W)
  have hG : pointBaseMap W (coefficientEmbedding (K := K) W)
      (NT0180GenericHeight.genericPoint W) =
      NT0180GenericHeight.genericPoint (baseCurve (K := K) W) := coefficientEmbedding_generic W
  rw [geometricAction_generic,hG] at hh
  rw [hh]
  rw [map_sub,map_one,LinearMap.sub_apply,Module.End.one_apply,geometricAction_pow]
  let G : (W.baseChange (baseFF (K := K) W)).toAffine.Point :=
    NT0180GenericHeight.genericPoint (baseCurve (K := K) W)
  let H : (W.baseChange (baseFF (K := K) W)).toAffine.Point :=
    NT0180Geometry.frobeniusHom (baseCurve (K := K) W)
      (NT0180GenericHeight.genericPoint (baseCurve (K := K) W))
  change G - fieldPointMap W (FiniteField.frobeniusAlgHom F (baseFF (K := K) W)^n) G = G-H
  congr 1
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  exact ⟨by rw [frobeniusAlgHom_pow_apply,FiniteField.frobeniusAlgHom_apply,hcard],
    by rw [frobeniusAlgHom_pow_apply,FiniteField.frobeniusAlgHom_apply,hcard]⟩

/-- Actual point count, with no kernel-cardinality or degree certificate. -/
theorem height_one_sub_pow_eq_card (n : ℕ) (hcard : Fintype.card K = Fintype.card F ^ n) :
    height W (polynomialPoint W (1-X^n)) = Nat.card (W.baseChange K).toAffine.Point := by
  rw [height_baseChange W _ (langPoint (baseCurve (K := K) W)) (lang_baseChange W n hcard),
    lang_height_eq_rational_card]

end
end NT0180ExtensionCounts

end

/-! Inlined proof component: NT0180TracePowers. -/
section

/-! Power traces of the genuine nonnegative multiplicative polynomial height.
Zero-height vectors lie in the radical, proved from integral nonnegativity. -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace NT0180TracePowers
open Polynomial
open NT0180Negation NT0180GenericHeight NT0180PolynomialHeight NT0180CharacteristicHeight
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
local instance : DecidableEq (FF W) := Classical.decEq _

def trace : ℤ[X] →+ ℤ where
  toFun f := QuadraticMap.polar (polynomialQuadraticHeight W) f 1
  map_zero' := by simp
  map_add' f g := by simp

lemma trace_apply (f : ℤ[X]) : trace W f =
    polynomialQuadraticHeight W (f+1) - polynomialQuadraticHeight W f - 1 := by
  simp [trace,QuadraticMap.polar,quadratic_one]

lemma trace_one : trace W 1 = 2 := by
  change QuadraticMap.polar (polynomialQuadraticHeight W) 1 1 = 2
  rw [QuadraticMap.polar_self,quadratic_one]
  norm_num

lemma trace_X : trace W X = (Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point := by
  have hh := quadratic_one_sub_X W
  rw [sub_eq_add_neg,QuadraticMap.map_add (polynomialQuadraticHeight W : ℤ[X] → ℤ),
    (polynomialQuadraticHeight W).map_neg,quadratic_one,quadratic_X,
    QuadraticMap.polar_neg_right,QuadraticMap.polar_comm] at hh
  change _ - trace W X = _ at hh
  omega

lemma trace_eq_zero_of_height_zero (f : ℤ[X]) (hf : polynomialQuadraticHeight W f = 0) :
    trace W f = 0 := by
  let Q := polynomialQuadraticHeight W
  have hplus : 0 ≤ Q ((2:ℤ) • f+1) := Int.natCast_nonneg _
  have hminus : 0 ≤ Q ((-2:ℤ) • f+1) := Int.natCast_nonneg _
  change Q f = 0 at hf
  rw [QuadraticMap.map_add (Q : ℤ[X] → ℤ),Q.map_smul,hf,quadratic_one,
    Q.polar_smul_left] at hplus hminus
  change 0 ≤ 2^2 * 0 + 1 + 2 * trace W f at hplus
  change 0 ≤ (-2)^2 * 0 + 1 + (-2) * trace W f at hminus
  omega

lemma trace_pow_recurrence (n : ℕ) :
    trace W (X^(n+2)) = ((Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point) *
      trace W (X^(n+1)) - (Fintype.card F : ℤ) * trace W (X^n) := by
  let a : ℤ := Fintype.card F+1-Nat.card W.toAffine.Point
  let q : ℤ := Fintype.card F
  let χ : ℤ[X] := X^2-a•X+q•1
  have hχ : polynomialQuadraticHeight W χ = 0 := by
    change (height W (polynomialPoint W χ) : ℤ) = 0
    have hh : height W (polynomialPoint W χ) = 0 := characteristic_height_zero W
    exact congrArg (fun z : ℕ => (z : ℤ)) hh
  have hh := trace_eq_zero_of_height_zero W (X^n*χ) (by
    rw [polynomialQuadraticHeight_mul,hχ,mul_zero])
  have hpoly : X^n*χ = X^(n+2) - a•X^(n+1)+q•X^n := by
    dsimp [χ]
    simp only [zsmul_eq_mul]
    ring
  rw [hpoly,map_add,map_sub,map_zsmul,map_zsmul] at hh
  simp only [smul_eq_mul] at hh
  change trace W (X^(n+2)) = a * trace W (X^(n+1)) - q * trace W (X^n)
  omega

lemma trace_pow_eq (α β : ℂ)
    (hs : α+β = ((Fintype.card F : ℤ)+1-Nat.card W.toAffine.Point : ℤ))
    (hp : α*β = Fintype.card F) (n : ℕ) :
    (trace W (X^n) : ℂ) = α^n+β^n := by
  push_cast at hs
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace_one]
  | one => simpa [trace_X] using hs.symm
  | more n h0 h1 =>
    rw [trace_pow_recurrence]
    push_cast
    rw [h1,h0,← hs,← hp]
    ring

lemma degree_one_sub_pow (n : ℕ) :
    polynomialQuadraticHeight W (1-X^n) = 1+(Fintype.card F : ℤ)^n-trace W (X^n) := by
  have hpow : polynomialQuadraticHeight W (X^n) = (Fintype.card F : ℤ)^n := by
    induction n with
    | zero => simp [quadratic_one]
    | succ n hn => rw [pow_succ,polynomialQuadraticHeight_mul,hn,quadratic_X,pow_succ]
  rw [sub_eq_add_neg,QuadraticMap.map_add (polynomialQuadraticHeight W : ℤ[X] → ℤ),
    (polynomialQuadraticHeight W).map_neg,quadratic_one,hpow,
    QuadraticMap.polar_neg_right,QuadraticMap.polar_comm]
  rfl

end
end NT0180TracePowers

end

/-! Inlined proof component: NT0180ExactAssembly. -/
section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
namespace GTM106Arith_Ch5_P142.GTM106.NumberTheoryBenchmark.Ch5
open scoped Classical
open WeierstrassCurve PowerSeries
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
  have hHasse : a^2 ≤ 4*(q:ℤ) := by
    have hh := NT0180LangCounting.rational_hasse_discriminant W
    rw [ha,← hq]
    nlinarith
  obtain ⟨α,β,hs,hp,hconj,hα,hβ⟩ := NT0180.complex_roots q a hHasse
  constructor
  · refine ⟨α,β,NT0180.quadratic_factorization a q α β hs hp,hconj,hα,hβ,?_⟩
    intro n hn
    obtain ⟨K,hKfield,hKfinite,hKalg,hdim,hcountK⟩ := hcount n hn
    letI := hKfield
    letI := hKfinite
    letI := hKalg
    have hcardK : Fintype.card K = Fintype.card F ^ n := by
      rw [Module.card_eq_pow_finrank (K := F),hdim]
    have hheight := NT0180ExtensionCounts.height_one_sub_pow_eq_card W n hcardK
    have hdeg := NT0180TracePowers.degree_one_sub_pow W n
    change (NT0180GenericHeight.height W
      (NT0180PolynomialHeight.polynomialPoint W (1-Polynomial.X^n)) : ℤ) = _ at hdeg
    rw [hheight,← hcountK] at hdeg
    have htrace := NT0180TracePowers.trace_pow_eq W α β
      (by simpa only [ha,← hq] using hs) (by simpa only [← hq] using hp) n
    have hdegC := congrArg (fun z : ℤ => (z : ℂ)) hdeg
    push_cast at hdegC
    rw [htrace,hq] at hdegC
    linear_combination hdegC
  · exact authority_characteristic q hq W E Φ a ha

end GTM106Arith_Ch5_P142.GTM106.NumberTheoryBenchmark.Ch5

end

#print axioms GTM106Arith_Ch5_P142.GTM106.NumberTheoryBenchmark.Ch5.thm_2_3_1
