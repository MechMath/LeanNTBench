/- @problem
id:          NT-0310
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex11
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/320
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.OrbitDoubleFunctor

namespace Neukirch_ANT_IV_6_Ex11
namespace Sec6B.IV_6_ex11

open CategoryTheory
open LeanNTBench.ClassField
open LeanNTBench.ClassField.Sec6B.IV_6_common
open OrbitFunctor

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Neukirch IV.6 Exercise 11, printed p. 308.

A double functor on the category of finite transitive coset G-sets,
satisfying the displayed double-coset induction formula, extends uniquely
up to compatible isomorphism to a G-modulation on all finite continuous
G-sets. The input functor laws apply to every actual equivariant map.
The existing inverse compatibility on conjugation is retained, now stated
for orbit isomorphisms. No extension, additivity, or full Mackey axiom is
included in the input data.

Unlike an arbitrary collection of subgroup-indexed maps, these data obey
all composition relations and identify different descriptions of the same
coset map. The uniqueness clause is a modulation isomorphism compatible
with the specified restriction, as required for categorical uniqueness. -/
theorem statement [TotallyDisconnectedSpace G] [T2Space G]
    (A : DoubleFunctor G) (hA : HasInductionFormula G A) :
    ∃ (B : GModulation G)
      (e : ∀ U : OpenSubgroup G, B.obj (orbit G U) ≃+ A.obj U),
      Extends G A B e ∧
      ∀ (B' : GModulation G)
        (e' : ∀ U : OpenSubgroup G, B'.obj (orbit G U) ≃+ A.obj U),
        Extends G A B' e' →
        ∃ η : GModulationHom G B B',
          (∀ X : BSet G, Function.Bijective (η.app X)) ∧
          ∀ (U : OpenSubgroup G) (x : B.obj (orbit G U)),
            e' U (η.app (orbit G U) x) = e U x := by
  sorry

end Sec6B.IV_6_ex11
end Neukirch_ANT_IV_6_Ex11
