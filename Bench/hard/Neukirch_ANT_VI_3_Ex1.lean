/- @problem
id:          NT-0359
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 3.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VI_3_Ex1.lean
status:      in-review
targets:     exercise_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/368
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_3_Ex1


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

/-- §3 Exercise 1: If the Galois extension `L|K` is **not cyclic**, then there are
only finitely many primes of `K` which **do not split** (do not decompose) in `L`.

"`v` does not split in `L`" means `v` stays essentially prime: there is a single
prime `𝔓` of `L` above it (`g(v) = 1`).  For an unramified `v` this forces the
decomposition group `⟨φ_𝔓⟩` to be all of `G(L|K)`, i.e. `G(L|K)` cyclic; hence
when `G(L|K)` is noncyclic the non-split primes are all ramified, so finite.

We encode "`v` does not split" **non-vacuously** as: the set of height-one primes
`w` of `𝓞_L` lying over `v` (`w ∩ 𝓞_K = v`, i.e. `w.LiesOver v`) is a
subsingleton — at most one prime above `v`, which (as there is always at least
one) means exactly one.  This is tied to the genuine splitting of `v` in `L`; it
is *not* free data.  The claim: `G(L|K)` noncyclic ⟹ `{v | v non-split}` is
finite.  The hypothesis `hncyc` is load-bearing (for cyclic `G`, Chebotarev gives
infinitely many inert primes). -/
theorem exercise_3_1 (K L : Type*) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsGalois K L]
    (hncyc : ¬ IsCyclic (L ≃ₐ[K] L)) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      {w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) |
        w.asIdeal.LiesOver v.asIdeal}.Subsingleton}.Finite := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_3_Ex1
