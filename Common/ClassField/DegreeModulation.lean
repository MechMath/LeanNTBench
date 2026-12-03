import Common.ClassField.Modulation

/-! The normalized degree map in Neukirch IV.6 Exercise 15, printed p. 309.
The predicate specifies the component of a modulation morphism by the actual
degree homomorphism on point stabilizers. It does not assert existence. -/
namespace LeanNTBench.ClassField
namespace DegreeModulation
open Sec6B Sec6B.IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The absolute residue degree of a pointed connected finite G-set:
the index of d(G_x) in the profinite integers. -/
noncomputable def absoluteDegree (d : G → ZHatModel) {X : BSet G}
    (x : X.carrier) : ℕ := (dImg G d x).index

/-- The components are d_x = d / [Ẑ : d(G_x)]. Multiplying out avoids a
chosen division operation on the profinite integers. For continuous
surjective d the index is positive, so this pins the component uniquely.
The concrete πᵃᵇ- and Ẑ-modulation conditions are supplied separately. -/
def IsNormalizedDegreeMap (d : G → ZHatModel)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (δ : GModulationHom G P Z) : Prop :=
  ∀ (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)),
    absoluteDegree G d x •
      ιZ X hX (δ.app X ((ιP X hX x).symm
        (Additive.ofMul (QuotientGroup.mk σ)))) = d (σ : G)

end DegreeModulation
end LeanNTBench.ClassField
