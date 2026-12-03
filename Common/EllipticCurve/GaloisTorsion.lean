import Mathlib

/-! Concrete geometric torsion data for an elliptic curve over a field. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

noncomputable local instance instDecidableEqKbarGaloisTorsion : DecidableEq Kbar := Classical.decEq Kbar

/-- The actual group of nonsingular points of `E` over the chosen algebraic
closure. -/
abbrev GeometricPoints := E⟮Kbar⟯

/-- Geometric points annihilated by multiplication by `m`. -/
abbrev torsionBy (m : ℕ) : AddSubgroup (GeometricPoints (Kbar := Kbar) E) :=
  { carrier := {P | m • P = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change m • a = 0 at ha
      change m • b = 0 at hb
      change m • (a + b) = 0
      rw [smul_add, ha, hb, add_zero]
    neg_mem' := by
      intro a ha
      change m • a = 0 at ha
      change m • -a = 0
      rw [smul_neg, ha, neg_zero] }

/-- The action of an automorphism over `K` on geometric points is the map on
Weierstrass coordinates furnished by Mathlib. -/
noncomputable def galoisPointMap (σ : Kbar ≃ₐ[K] Kbar) :
    GeometricPoints (Kbar := Kbar) E →+ GeometricPoints (Kbar := Kbar) E :=
  Point.map σ.toAlgHom

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
theorem galoisPointMap_one (P : GeometricPoints (Kbar := Kbar) E) :
    galoisPointMap E (1 : Kbar ≃ₐ[K] Kbar) P = P := by
  exact Point.map_id P

omit [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [E.IsElliptic] in
theorem galoisPointMap_mul (σ τ : Kbar ≃ₐ[K] Kbar)
    (P : GeometricPoints (Kbar := Kbar) E) :
    galoisPointMap E (σ * τ) P =
      galoisPointMap E σ (galoisPointMap E τ P) := by
  simpa only [galoisPointMap] using (Point.map_map τ.toAlgHom σ.toAlgHom P).symm

noncomputable instance : MulAction (Kbar ≃ₐ[K] Kbar)
    (GeometricPoints (Kbar := Kbar) E) where
  smul σ P := galoisPointMap E σ P
  one_smul := galoisPointMap_one E
  mul_smul := galoisPointMap_mul E

/-- A Tate-module point is a sequence of geometric `ℓ^n`-torsion points whose
successive terms are related by multiplication by `ℓ`. -/
abbrev TateModule (ℓ : ℕ) :=
  {P : ℕ → GeometricPoints (Kbar := Kbar) E //
    (∀ n : ℕ, (ℓ ^ n) • P n = 0) ∧ (∀ n : ℕ, ℓ • P (n + 1) = P n)}

/-- The Galois action on the compatible sequence is induced at each finite
torsion level by the action on its geometric point. -/
noncomputable def galoisTateMap (ℓ : ℕ) (σ : Kbar ≃ₐ[K] Kbar)
    (P : TateModule (Kbar := Kbar) E ℓ) : TateModule (Kbar := Kbar) E ℓ :=
  ⟨fun n => galoisPointMap E σ (P.1 n), by
    constructor
    · intro n
      rw [← map_nsmul, P.2.1 n]
      exact map_zero _
    · intro n
      rw [← map_nsmul, P.2.2 n]⟩

noncomputable instance (ℓ : ℕ) : MulAction (Kbar ≃ₐ[K] Kbar)
    (TateModule (Kbar := Kbar) E ℓ) where
  smul σ P := galoisTateMap E ℓ σ P
  one_smul := by
    intro P
    apply Subtype.ext
    funext n
    exact galoisPointMap_one E (P.1 n)
  mul_smul := by
    intro σ τ P
    apply Subtype.ext
    funext n
    exact galoisPointMap_mul E σ τ (P.1 n)

/-- The inertia subgroup at a valuation subring of the algebraic closure fixes
every geometric `m`-torsion point. -/
def IsInertiaTrivialOnTorsion (𝒪 : ValuationSubring Kbar) (m : ℕ) : Prop :=
  ∀ σ ∈ 𝒪.inertiaSubgroup K,
    ∀ P ∈ torsionBy (Kbar := Kbar) E m,
      galoisPointMap E (σ : Kbar ≃ₐ[K] Kbar) P = P

/-- The inertia subgroup fixes every compatible torsion sequence in the Tate
module. -/
def IsInertiaTrivialOnTate (𝒪 : ValuationSubring Kbar) (ℓ : ℕ) : Prop :=
  ∀ σ ∈ 𝒪.inertiaSubgroup K,
    ∀ P : TateModule (Kbar := Kbar) E ℓ,
      galoisTateMap E ℓ (σ : Kbar ≃ₐ[K] Kbar) P = P

end LeanNTBench.EllipticCurve
