/- @problem
id:          NT-0213
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_2_5.lean
status:      in-review
targets:     ex_2_5
interface:   concrete
issue:       https://github.com/EonMath/LeanNTBench/issues/223
upstream:
reviewed_by:
defects:
-/
import Common.Iwasawa.PadicUnramifiedElliptic

namespace Greenberg_Ex_2_5

set_option autoImplicit false

open LeanNTBench.Iwasawa

/-- **Exercise 2.5.** Let `K_v/ℚ_l` be finite, `l ≠ p`, and let `E/K_v`
have good reduction. The action on `E[p^∞]` is unramified. Then the continuous
first cohomology of the unramified Galois quotient with these coefficients
vanishes, as does the continuous first cohomology with `E(L_v)_p` coefficients
for every unramified intermediate extension `L_v/K_v`.

The witness `hI` is part of the conclusion: proving that inertia fixes
`E[p^∞]` is one of the obligations of the exercise. It then defines the
actual descended Galois action used in the first cohomology group. -/
theorem ex_2_5 {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hlp : l ≠ p)
    (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    [(E.minimal (finitePadicIntegerRing l K)).HasGoodReduction
      (finitePadicIntegerRing l K)] :
    ∃ hI : IsUnramifiedTorsionAction K (PadicAlgCl l) E p
        (padicClosureIntegerRing l),
      Subsingleton (UnramifiedEllipticH1 K (PadicAlgCl l) E p
        (padicClosureIntegerRing l) hI) ∧
      ∀ L : IntermediateField K (PadicAlgCl l),
        IsUnramifiedSubextension l K L →
        Subsingleton (RationalEllipticH1 K (PadicAlgCl l) E p L) := by
  sorry

end Greenberg_Ex_2_5
