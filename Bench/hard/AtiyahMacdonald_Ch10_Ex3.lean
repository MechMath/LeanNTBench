/- @problem
id:          NT-0097
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex3.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/106
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch10_Ex3



universe u


/- ═══════════════ AM 10.3 — ⋂ 𝔞ⁿM = ⋂_{𝔪 ⊇ 𝔞} Ker(M → M_𝔪); M̂ = 0 ⟺ Supp(M) ∩ V(𝔞) = ∅ ═══════════════ -/

namespace AM_10_ex3

/-- **A&M, Chapter 10, Exercise 3, first part.** "Let `A` be a Noetherian ring,
`𝔞` an ideal and `M` a finitely-generated `A`-module. … prove that
`⋂_{n=1}^∞ 𝔞ⁿM = ⋂_{𝔪 ⊇ 𝔞} Ker(M → M_𝔪)`, where `𝔪` runs over all maximal
ideals containing `𝔞`."

`M_𝔪` is the localization `LocalizedModule 𝔪.primeCompl M` and `M → M_𝔪` is
`LocalizedModule.mkLinearMap`. -/
theorem statement_a (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (⨅ n : ℕ, a ^ (n + 1) • (⊤ : Submodule A M)) =
      ⨅ (m : Ideal A) (hm : m.IsMaximal) (_ : a ≤ m),
        LinearMap.ker
          (LocalizedModule.mkLinearMap (m.primeCompl (hp := hm.isPrime)) M) := by
  sorry

/-- **A&M, Chapter 10, Exercise 3, second part.** "Deduce that
`M̂ = 0 ⟺ Supp(M) ∩ V(𝔞) = ∅` (in `Spec(A)`). [Here
`M̂ = lim← M/𝔞ⁿM` denotes the `𝔞`-adic completion of `M`.]"

The `𝔞`-adic completion is Mathlib's `AdicCompletion a M` (the inverse limit
of the `M/𝔞ⁿM`); `M̂ = 0` is `Subsingleton (AdicCompletion a M)`; the support
is `Module.support A M` and `V(𝔞)` is `PrimeSpectrum.zeroLocus 𝔞`. -/
theorem statement_b (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Subsingleton (AdicCompletion a M) ↔
      Module.support A M ∩ PrimeSpectrum.zeroLocus (a : Set A) = ∅ := by
  sorry

end AM_10_ex3

end AtiyahMacdonald_Ch10_Ex3
