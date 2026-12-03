# NT-0324 source and binder audit

The [pinned source](https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_easy.tex#L701)
states Neukirch I.(9.3) for a Galois extension of algebraic number
fields, a prime above `p`, and its decomposition field. The
[source's notation paragraph](https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_easy.tex#L698)
identifies `A`, `B`, and `C` as the corresponding rings of integers.

Before repair, Lean elaborated `statement_i` using only `B`, `C`, and
`P`; it omitted the fields `K`, `L`, `Z` and
`IsDecompositionField`. The other three targets likewise omitted the
decomposition-field condition and every field. For arbitrary ring towers
their conclusions are false. The section comments did not affect the
elaborated types.

The repaired declarations explicitly retain the field and ring tower,
fraction-ring and integral-closure identifications, Galois action, and
`IsDecompositionField K L P Z`. They also state finite quotients of
`A` and torsion-free ring embeddings. Both hold for rings of integers
of number fields; the latter is also forced by the embeddings into
fields. These properties support Mathlib's decomposition-field rank
formula and tower ramification lemmas. None assumes nonsplitting or
either ramification conclusion.

All four targets remain `sorry` in `Bench`. The standalone
`solutions/Neukirch_ANT_I_9_3.lean` proves all four. Part (i) uses
Galois transitivity on primes and the decomposition group's fixed
prime. Part (iii) compares the decomposition-field rank formula with
the fundamental identity over `Z`, then cancels the positive upper
ramification factors. Part (ii) follows from the tower formulas.
