/- @problem
id:          NT-0317
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex18
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex18.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/327
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.ModulationReciprocity

namespace Neukirch_ANT_IV_6_Ex18
namespace Sec6B.IV_6_ex18
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common ModulationReciprocity CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Neukirch IV.6 Exercise 18 (p. 309): the pair (d,v) defines the
canonical reciprocity homomorphism. The finite-level Frobenius/prime-element
formula (5.2) pins this map. Its existence and uniqueness are conclusions;
no reciprocity map is supplied in the hypotheses. -/
theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    (hv : LeanNTBench.ClassField.Sec6B.IV_6_ex17.IsHenselianVal G d hd Zmod ιZ hZ A v)
    (hyp : LeanNTBench.ClassField.Sec6B.IV_6_ex18.Hyp18 G d hd Zmod A v)
    (X Y : BSet G) (f : X ⟶ Y) (hf : IsGaloisMap G f) :
    ∃! r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range),
      IsReciprocity G d hd Zmod ιZ A v f r := by
  sorry

end Sec6B.IV_6_ex18
end Neukirch_ANT_IV_6_Ex18
