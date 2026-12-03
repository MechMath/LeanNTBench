import Common.Iwasawa.ContinuousH1

set_option autoImplicit false
noncomputable section

/-!
# Actual cyclotomic torsion and its continuous Galois cohomology

The coefficient group consists of p-power roots of unity in the algebraic
closure. Its action is the actual field-automorphism action on units.
Only objects are constructed; no Kummer, duality, or corank theorem occurs.
-/
namespace LeanNTBench.Iwasawa

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- The p-power roots of unity in the algebraic closure, written additively. -/
abbrev CyclotomicTorsion :=
  Additive (CommGroup.primaryComponent (AlgebraicClosure K)ˣ p)

/-- The actual Galois action on p-power roots of unity. -/
noncomputable def cyclotomicAction (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    CyclotomicTorsion p K →+ CyclotomicTorsion p K :=
  MonoidHom.toAdditive
    { toFun := fun u =>
        ⟨Units.map σ.toMonoidHom u, by
          obtain ⟨n, hn⟩ := u.property
          refine ⟨n, ?_⟩
          exact (MulEquiv.orderOf_eq (Units.mapEquiv σ.toRingEquiv.toMulEquiv) u.val).trans hn⟩
      map_one' := by apply Subtype.ext; exact map_one _
      map_mul' := by intro u v; apply Subtype.ext; exact map_mul _ _ _ }

/-- H0 of the actual cyclotomic torsion representation. -/
abbrev CyclotomicH0 := fixedSubgroup (cyclotomicAction p K)

/-- Continuous H1 of the actual cyclotomic torsion representation, with
Krull topology on the absolute Galois group and discrete coefficients. -/
abbrev CyclotomicH1 := ContinuousH1 (cyclotomicAction p K)

end LeanNTBench.Iwasawa
