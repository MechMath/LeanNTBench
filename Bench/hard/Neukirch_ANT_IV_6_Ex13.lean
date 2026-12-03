/- @problem
id:          NT-0312
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/322
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.Modulation

namespace Neukirch_ANT_IV_6_Ex13.Sec6B.IV_6_ex13

open CategoryTheory LeanNTBench.ClassField.Sec6B.IV_6_common
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- **Neukirch IV.§6, Exercise 13** (book p. 308).

"Let `A` be a `G`-modulation. For every connected finite `G`-set `X`, let
`NA(X) = ⋂ f_* A(Y)`, where the intersection is over all Galois maps
`f : Y → X`. Show that `NA(X)` defines a `G`-submodulation `NA` of `A`, the
**modulation of universal norms**."

Encoding.  "`NA` is a `G`-submodulation of `A`" is: there is a `G`-modulation
`NA` and a homomorphism of modulations `ι : NA → A` whose components are all
injective (a subobject), such that for every connected `X` the image of the
component `ι(X)` is exactly the intersection
`⋂_{Y} ⋂_{f : Y → X} ⋂_{f Galois} (A.push f).range` of the images of the norm
maps `f_* = A.push f` over all Galois covers `f : Y → X`. -/
theorem statement (A : GModulation G) :
    ∃ (NA : GModulation G) (ι : GModulationHom G NA A),
      (∀ X : BSet G, Function.Injective (ι.app X)) ∧
      (∀ X : BSet G, IsConn G X →
        (ι.app X).range =
          ⨅ (Y : BSet G) (f : Y ⟶ X) (_ : IsGaloisMap G f), (A.push f).range) := by
  sorry


end Neukirch_ANT_IV_6_Ex13.Sec6B.IV_6_ex13
