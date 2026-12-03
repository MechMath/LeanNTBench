# NT-0327 source and statement audit

The benchmark source is [NTbenchmark_easy.tex, I.§9 Ex.4 (Hint)](https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_easy.tex#L715-L718).
The hint states that, for a normal
closure `N/K` of `L/K`, the rule `HσG_𝔓 ↦ σ𝔓 ∩ L` is a bijection from
`H\G/G_𝔓` to primes of `L` above `𝔭`. In particular, the ring map
`O_L → O_N` is an inclusion.

The previous Lean statement asked only that the image of `C → B` contain
every element fixed by `H`; this is the surjectivity half of identifying `C`
with that fixed ring. It did not require the map to be injective. A
counterexample has trivial `G`, `A = B = k` for a field `k`, `C = k × k`, the
diagonal `A → C`, and first projection `C → B`. The fixed-element condition
holds, but the double-coset set has one element while `C` has two prime ideals
above `(0)`.

The repair adds `hCB : Function.Injective (algebraMap C B)`, expressing the
inclusion in the source. The solution proves the statement with this
hypothesis by constructing the actual map on double cosets. It uses the
fixed-ring condition to obtain `IsGaloisGroup H C B`, integral lying-over,
and prime-ideal transitivity under `G` and `H`. The old section-level
`[p.IsMaximal]` was automatically omitted from the elaborated theorem; it
was removed from the binder list because the source requires only a prime.
