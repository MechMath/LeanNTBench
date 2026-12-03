/- @problem
id:          NT-0314
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex15.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/324
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.DegreeModulation

namespace Neukirch_ANT_IV_6_Ex15
namespace Sec6B.IV_6_ex15
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Neukirch IV.6 Exercise 15, first assertion: the degree homomorphism
induces the profinite-integer modulation, with pull given by ramification
index and push by residue degree on connected finite G-sets. -/
theorem statement_a
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    ∃ (Zmod : GModulation G)
      (ι : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel)),
      LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ι := by
  sorry

/-- Neukirch IV.6 Exercise 15, second assertion (printed p. 309).
The source πᵃᵇ-modulation uses actual stabilizer abelianizations, transfer,
inclusion and conjugation maps. Its degree morphism has component
`d_x = d / [Ẑ : d(G_x)]`, as shown in the book's commutative triangle.
The defining equation is multiplied by the index to avoid chosen division.
No existence of this morphism is included in the input. -/
theorem statement_b
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (Pmod : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (hP : LeanNTBench.ClassField.Sec6B.IV_6_ex20.IsPiAbModulation G Pmod ιP) :
    ∃ δ : GModulationHom G Pmod Zmod,
      IsNormalizedDegreeMap G d Pmod Zmod ιP ιZ δ := by
  sorry

end Sec6B.IV_6_ex15
end Neukirch_ANT_IV_6_Ex15
