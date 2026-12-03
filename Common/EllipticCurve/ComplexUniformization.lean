import Common.EllipticCurve.PolynomialMorphism

set_option autoImplicit false
noncomputable section

/-!
# Complex lattice uniformization data

The lattice is a discrete full Z-lattice in C as a real vector space. The
quotient is identified with the actual complex points by an additive
equivalence whose lift is holomorphic in projective affine charts. This
records the analytic uniformization allowed in Silverman III Exercise 3.8;
no torsion count or algebraic degree formula is included.
-/
namespace LeanNTBench.EllipticCurve

open scoped WeierstrassCurve.Affine
open Filter Topology

variable (E : WeierstrassCurve ℂ) [E.IsElliptic]

/-- The projective representative of a point obtained from a lattice quotient. -/
def uniformizationCoordinates (L : Submodule ℤ ℂ)
    (u : (ℂ ⧸ L.toAddSubgroup) ≃+ E⟮ℂ⟯) (z : ℂ) : Fin 3 → ℂ :=
  pointCoordinates E (u (QuotientAddGroup.mk z))

/-- A full complex lattice and a holomorphic additive uniformization.
Holomorphicity is expressed on the standard affine charts of projective
space. Bijectivity is part of the additive equivalence; hence the induced
holomorphic map of Riemann surfaces is a complex analytic isomorphism. -/
structure ComplexUniformization where
  lattice : Submodule ℤ ℂ
  discrete : DiscreteTopology lattice
  spans : Submodule.span ℝ (lattice : Set ℂ) = ⊤
  toAddEquiv : (ℂ ⧸ lattice.toAddSubgroup) ≃+ E⟮ℂ⟯
  holomorphic : ∀ z : ℂ, ∃ i : Fin 3,
    uniformizationCoordinates E lattice toAddEquiv z i ≠ 0 ∧
    (∀ᶠ w in 𝓝 z, uniformizationCoordinates E lattice toAddEquiv w i ≠ 0) ∧
    ∀ j : Fin 3, AnalyticAt ℂ
      (fun w => uniformizationCoordinates E lattice toAddEquiv w j /
        uniformizationCoordinates E lattice toAddEquiv w i) z

end LeanNTBench.EllipticCurve
