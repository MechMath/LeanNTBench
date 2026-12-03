import Common.EllipticCurve.GaloisTorsion

/-! Locally polynomial maps between smooth projective Weierstrass cubics. -/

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

/-- An isogeny presented as a regular map of projective cubics. At each
geometric point, the map has a polynomial presentation on a homogeneous
basic-open neighborhood. The local presentation may vary with the point;
this permits nontrivial pullbacks of the hyperplane line bundle, which a
single global polynomial triple can exclude. The point homomorphism is tied
to the actual projective formulas, and its kernel is finite. -/
structure RegularIsogeny where
  toPointHom : E₁⟮Kbar⟯ →+ E₂⟮Kbar⟯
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
        (WeierstrassCurve.Projective.Point.fromAffine (toPointHom Q)).point =
          (⟦evaluateForms forms (pointCoordinates E₁ Q)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar)
  galoisEquivariant : ∀ (σ : Kbar ≃ₐ[K] Kbar) P,
    toPointHom (galoisPointMap E₁ σ P) =
      galoisPointMap E₂ σ (toPointHom P)
  finiteKernel : Finite toPointHom.ker
  nonconstant : ∃ P, toPointHom P ≠ 0

/-- The Galois action on the geometric kernel comes from coordinate
conjugation; no action is selected independently. -/
noncomputable def RegularIsogeny.galoisKernelMap
    (φ : RegularIsogeny (Kbar := Kbar) E₁ E₂)
    (σ : Kbar ≃ₐ[K] Kbar) : φ.toPointHom.ker → φ.toPointHom.ker :=
  fun P => ⟨galoisPointMap E₁ σ P.1, by
    change φ.toPointHom (galoisPointMap E₁ σ P.1) = 0
    rw [φ.galoisEquivariant σ P.1, P.2]
    exact map_zero _⟩

/-- The pointwise defining identities of the dual of a degree-`m` isogeny.
Both maps remain regular algebraic morphisms in this definition. -/
def RegularIsogeny.IsDualOf
    (φ : RegularIsogeny (Kbar := Kbar) E₁ E₂)
    (φhat : RegularIsogeny (Kbar := Kbar) E₂ E₁)
    (m : ℕ) : Prop :=
  (∀ P : E₁⟮Kbar⟯, φhat.toPointHom (φ.toPointHom P) = m • P) ∧
  (∀ Q : E₂⟮Kbar⟯, φ.toPointHom (φhat.toPointHom Q) = m • Q)

variable (E₃ : WeierstrassCurve K) [E₃.IsElliptic]

/-- Restriction of the first isogeny sends the kernel of a composite into
the kernel of its second factor. -/
noncomputable def RegularIsogeny.forwardKernelMap
    (φ : RegularIsogeny (Kbar := Kbar) E₁ E₂)
    (ψ : RegularIsogeny (Kbar := Kbar) E₂ E₃)
    (ψφ : RegularIsogeny (Kbar := Kbar) E₁ E₃)
    (hcomp : ∀ P, ψφ.toPointHom P = ψ.toPointHom (φ.toPointHom P)) :
    ψφ.toPointHom.ker → ψ.toPointHom.ker :=
  fun P => ⟨φ.toPointHom P.1, by
    have hP : ψφ.toPointHom P.1 = 0 := P.2
    rw [hcomp P.1] at hP
    exact hP⟩

/-- The kernel of the dual of the second factor embeds in the kernel of
the dual composite. -/
noncomputable def RegularIsogeny.dualKernelMap
    (φhat : RegularIsogeny (Kbar := Kbar) E₂ E₁)
    (ψhat : RegularIsogeny (Kbar := Kbar) E₃ E₂)
    (ψφhat : RegularIsogeny (Kbar := Kbar) E₃ E₁)
    (hcomp : ∀ Q, ψφhat.toPointHom Q = φhat.toPointHom (ψhat.toPointHom Q)) :
    ψhat.toPointHom.ker → ψφhat.toPointHom.ker :=
  fun Q => ⟨Q.1, by
    change ψφhat.toPointHom Q.1 = 0
    rw [hcomp Q.1, Q.2, map_zero]⟩

end LeanNTBench.EllipticCurve
