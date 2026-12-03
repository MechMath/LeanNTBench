import Common.ClassField.OrbitCosetDecomposition

/-! The orbit form of the Mackey formula for transfer. This supplies the
base-change law required to define the concrete fundamental-group modulation. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open scoped BigOperators
variable {K B : Type*} [Group K] [CommGroup B]

instance cosetStabilizerFiniteIndex (J H : Subgroup K) [J.FiniteIndex]
    (q : K ⧸ J) : (MulAction.stabilizer H q).FiniteIndex := by
  letI : Finite (H ⧸ MulAction.stabilizer H q) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer H q)
      (MulAction.injective_ofQuotientStabilizer H q)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Restricting transfer to a subgroup decomposes as the product of transfers
from the stabilizers of its orbits on the coset space. -/
theorem transfer_mackey_orbits (J H : Subgroup K) [J.FiniteIndex]
    (φ : J →* B) (h : H) :
    letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
    MonoidHom.transfer φ (h : K) =
      ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
        MonoidHom.transfer (φ.comp (cosetStabilizerConjugation J H o.out)) h := by
  classical
  letI : Fintype (K ⧸ J) := J.fintypeQuotientOfFiniteIndex
  letI : Fintype (MulAction.orbitRel.Quotient H (K ⧸ J)) := Fintype.ofFinite _
  letI (o : MulAction.orbitRel.Quotient H (K ⧸ J)) :
      Fintype (H ⧸ MulAction.stabilizer H o.out) :=
    (MulAction.stabilizer H o.out).fintypeQuotientOfFiniteIndex
  let s (o : MulAction.orbitRel.Quotient H (K ⧸ J)) :
      H ⧸ MulAction.stabilizer H o.out → H := Quotient.out
  have hs (o) : Function.RightInverse (s o) QuotientGroup.mk := Quotient.out_eq'
  let t := orbitCosetRepresentative J H s
  have ht : Function.RightInverse t QuotientGroup.mk :=
    orbitCosetRepresentative_rightInverse J H s hs
  let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
  rw [transfer_eq_prod_towerActionElement J φ t ht (h : K)]
  calc
    ∏ q : K ⧸ J, φ (towerActionElement J t ht (h : K) q) =
        ∏ a : (o : MulAction.orbitRel.Quotient H (K ⧸ J)) ×
            (H ⧸ MulAction.stabilizer H o.out),
          φ (towerActionElement J t ht (h : K) (E.symm a)) :=
      (E.symm.prod_comp _).symm
    _ = ∏ a : (o : MulAction.orbitRel.Quotient H (K ⧸ J)) ×
            (H ⧸ MulAction.stabilizer H o.out),
          (φ.comp (cosetStabilizerConjugation J H a.1.out))
            (towerActionElement (MulAction.stabilizer H a.1.out)
              (s a.1) (hs a.1) h a.2) := by
      apply Finset.prod_congr rfl
      intro a _
      apply congrArg φ
      apply Subtype.ext
      exact orbitCosetRepresentative_factor J H s hs h a.1 a.2
    _ = ∏ o : MulAction.orbitRel.Quotient H (K ⧸ J),
          ∏ q : H ⧸ MulAction.stabilizer H o.out,
            (φ.comp (cosetStabilizerConjugation J H o.out))
              (towerActionElement (MulAction.stabilizer H o.out) (s o) (hs o) h q) :=
      Fintype.prod_sigma _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro o _
      exact (transfer_eq_prod_towerActionElement (MulAction.stabilizer H o.out)
        (φ.comp (cosetStabilizerConjugation J H o.out)) (s o) (hs o) h).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
